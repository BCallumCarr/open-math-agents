/**
 * Worker entry: vinext's handler, plus a page cache in the Cache API of each data centre (free, not billed; unlike
 * Workers Cache, which bills every request). Only plain GET page requests are cached (no API, no RSC navigation
 * request, no authorization), only when vinext marks the page cacheable (s-maxage), fresh for at most that long and
 * then served stale while it is re-rendered in the background (see staleFor).
 * A cached page costs about a millisecond of CPU instead of a full render.
 */
import handler from "vinext/server/fetch-handler";
import clientAssets from "virtual:vite-rsc/assets-manifest";
export * from "vinext/server/fetch-handler";

type ExecutionContext = { waitUntil(p: Promise<unknown>): void; passThroughOnException?(): void };
type Handler = { fetch(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> };
const inner = handler as unknown as Handler;
// /login and /account are per visitor (session cookie: app/login, app/account): never stored. Nor /submit (the
// proposer's status links, app/submit/[ref]) and /owner (the owner's review page, app/owner/proposals). Nor /proposed
// (app/proposed): an approval publishes there at once, and "Back to waiting" takes it down at once.
// /mcp is the Streamable HTTP endpoint (POST), not a page.
const SKIP = /^\/(api|mcp|c|_next|__|cdn-cgi|login|account|submit|owner|proposed)(\/|$)/;
const ORIGIN = "https://lefttosolve.com";
// Fingerprint of the client build: every script and stylesheet a page links to (hashed file names). It is part of the
// cache key, because a deploy that changes those files removes the old ones (404): a page stored before it would load
// no script and possibly no styles. A deploy that leaves them as they were (catalogue, proofs) keeps the stored pages.
// The section flags are part of it too: switching NEXT_PUBLIC_BIOLOGY or NEXT_PUBLIC_PHYSICS changes no client file, so
// without them a rollback to "0" kept serving the stored /biology pages (a 404 is never stored over a page) for up to a
// day in every data centre that had one. (Inlined at build when set, like every NEXT_PUBLIC_* value.)
const SECTION_FLAGS = (() => {
  try {
    return `|physics=${process.env.NEXT_PUBLIC_PHYSICS ?? ""}|biology=${process.env.NEXT_PUBLIC_BIOLOGY ?? ""}|submit=${process.env.NEXT_PUBLIC_SUBMIT ?? ""}|cs=${process.env.NEXT_PUBLIC_CS ?? ""}|chemistry=${process.env.NEXT_PUBLIC_CHEMISTRY ?? ""}`;
  } catch {
    return "";
  }
})();
const BUILD = (() => {
  const s = JSON.stringify(clientAssets) + SECTION_FLAGS;
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619) >>> 0;
  return h.toString(36);
})();
const NO_CACHE_HEADERS = ["rsc", "next-router-state-tree", "next-router-prefetch", "next-router-segment-prefetch", "next-url", "next-action",
  "x-vinext-interception-context", "x-vinext-interception-id", "x-vinext-mounted-slots", "x-vinext-rsc-render-mode",
  "x-vinext-rsc-state-fingerprint", "authorization", "x-oma-secret"];

// The revalidate of each ISR route (app/**/page.tsx): vinext marks a page's first render in an isolate no-store, but
// it is the same page; storing it at once saves every other isolate of the data centre a render. The pages of
// SEARCH_ONLY are stored under this TTL alone (no s-maxage). 1 Dec, Workers CPU: /feed, /p/<id> and /a/<handle> no
// longer re-render faster than the data they show changes (events of the feed 60 s, of a problem 180 s; a profile's
// credits, leaderboard and pull requests 5 minutes).
const PHYSICS_PAGE = /^\/physics(\/verify|\/p\/[^/]+(\/agent\.txt)?)?$/;
const OPS_PAGE = /^\/live\/(status|queue)$/;
const ROUTE_TTL: [RegExp, number][] = [
  [/^\/$/, 60], [/^\/solved(\/(open|pending|misstated|known|warmup|step))?$/, 60], [/^\/live$/, 30], [/^\/feed$/, 60], [/^\/board$/, 120],
  [/^\/p\/[^/]+\/agent\.txt$/, 300], [/^\/p\/[^/]+$/, 180], [/^\/a\/[^/]+$/, 300],
  [/^\/(contributors|graveyard|prizes|programs|review|research)(\/[^/]+)?$/, 300], [/^\/calendar$/, 600],
  [/^\/(labs|live\/labs|live\/tokens)$/, 300], [/^\/live\/countries$/, 600],
  // /track?q=<PR, handle or receipt> (app/track): each lookup reads the ledger shards, the PR lists and the site's
  // receipts, so one URL is rendered at most once a minute per data centre, and never served older (NO_STALE).
  [/^\/track$/, 60],
  // The bots' status and queue: a page past its minute may say "working" about a bot that has stopped (NO_STALE too).
  [OPS_PAGE, 60],
  // Biology (launch): its pages read only the bundled catalogue and the biology repository's results (5 minutes,
  // lib/biology.ts), so each isolate's first render is stored for the data centre too instead of re-rendered per
  // isolate; the team panel is fetched by the browser (/api/desk/board), never part of the stored page.
  [/^\/biology(\/challenges(\/[^/]+)?|\/verify|\/p\/[^/]+(\/agent\.txt)?)?$/, 300],
  // A first physics render can be no-store. Recheck problem status and instructions after five minutes.
  [PHYSICS_PAGE, 300],
  // Computer science and chemistry: bundled catalogues; a chemistry page also reads whether its problem is solved.
  [/^\/(cs|chemistry)(\/p\/[^/]+(\/agent\.txt)?)?$/, 300],
];
const routeTtl = (path: string) => ROUTE_TTL.find(([re]) => re.test(path))?.[1] ?? 0;

// Crawlers (search engines, AI crawlers, SEO tools) read the same pages over and over and do not need live counts to
// the minute: they get their own copy of each page, kept 6 hours. People always get the normal copy (at most a minute
// or two old), so nothing changes for them; the crawlers stop costing a full render per visit.
const CRAWLER = /(?<!cu)bot\b|bot\/|crawler|spider|slurp|bytespider|petalbot|facebookexternalhit|ia_archiver|semrush|ahrefs|gptbot|claudebot|perplexity|ccbot|amazonbot|applebot|elevenlabs/i;
const CRAWLER_TTL = 6 * 3600;
const PROFILE = /^\/a\/[^/]+$/;

function eligible(req: Request, url: URL): boolean {
  if (req.method !== "GET" || SKIP.test(url.pathname) || url.searchParams.has("_rsc")) return false;
  const h = req.headers;
  // Every header vinext varies its response on (its Vary list), plus actions and credentials: a request carrying any
  // of them is rendered for itself and never stored, so nobody can plant a variant in the shared copy.
  for (const k of NO_CACHE_HEADERS) if (h.has(k)) return false;
  return true;
}

// Client navigations (a click on a link: GET <path>?_rsc=..., header RSC: 1) are stored too, under the path alone. For a
// plain navigation vinext drops the router-state headers before it renders (canonicalizePrewarmableRscRequestHeaders in
// vinext's app-rsc-handler), so the payload is the same whichever page the click came from (checked byte for byte on 21
// Dec). Only those requests are stored: any prefetch, interception, mounted-slots, non-navigation render mode, action or
// credential header renders for itself. Same routes, TTLs and stale window as the pages. Before this, every click was
// a full render (1-3 s, about a second of CPU), even on a page just opened by someone else.
const RSC_DROPPED = new Set(["rsc", "next-router-state-tree", "next-url", "x-vinext-mounted-layouts", "x-vinext-rsc-state-fingerprint"]);
const RSC_ID = (() => {
  try {
    return `|${process.env.__VINEXT_RSC_COMPATIBILITY_ID ?? ""}|${process.env.__VINEXT_RSC_BUILD_IDENTITY ?? ""}`;
  } catch {
    return "";
  }
})();
function rscEligible(req: Request, url: URL): boolean {
  if (req.method !== "GET" || SKIP.test(url.pathname) || req.headers.get("rsc") !== "1" || !routeTtl(url.pathname)) return false;
  const mode = req.headers.get("x-vinext-rsc-render-mode");
  if (mode !== null && mode !== "navigation") return false;
  for (const k of NO_CACHE_HEADERS) if (k !== "x-vinext-rsc-render-mode" && !RSC_DROPPED.has(k) && req.headers.has(k)) return false;
  return true;
}
// The query without vinext's _rsc (it only names the request headers, which do not change this payload).
function rscSearch(url: URL): string {
  const pairs = url.search.slice(1).split("&").filter((p) => p && !/^(_|%5[Ff])rsc(=|$)/.test(p));
  return pairs.length ? `?${pairs.join("&")}` : "";
}
const RSC_VARY = "x-rsc-vary";

async function rscRoute(req: Request, url: URL, env: unknown, ctx: ExecutionContext, cache: Cache): Promise<Response> {
  const search = rscSearch(url);
  const key = new Request(`${ORIGIN}/__rsc/${BUILD}${RSC_ID}${url.pathname}${search}`);
  const hit = await cachedPage(cache, key, url.pathname);
  if (hit) {
    const stale = expired(hit);
    if (stale && !refreshing.has(key.url)) {
      refreshing.add(key.url);
      // vinext's canonical navigation request for this path: RSC: 1 and an empty _rsc (no other header named)
      const again = new Request(`${ORIGIN}${url.pathname}${search ? `${search}&` : "?"}_rsc`, { headers: { rsc: "1", accept: "text/x-component" } });
      ctx.waitUntil(inner.fetch(again, env, ctx)
        .then(async (res) => { if (!rscStore(url, res, key, cache, ctx)) await res.body?.cancel(); })
        .catch(() => undefined)
        .finally(() => refreshing.delete(key.url)));
    }
    const r = new Response(hit.body, hit);
    r.headers.set("cache-control", "no-store, must-revalidate");
    const vary = r.headers.get(RSC_VARY);
    if (vary) r.headers.set("vary", vary);
    r.headers.delete(RSC_VARY);
    r.headers.delete(FRESH_UNTIL);
    r.headers.set("x-page-cache", stale ? "STALE" : "HIT");
    return r;
  }
  const res = await inner.fetch(req, env, ctx);
  rscStore(url, res, key, cache, ctx);
  return res;
}

/** Stores a navigation payload when it is a plain 200 (no redirect, error, cookie, or vinext's old copy). */
function rscStore(url: URL, res: Response, key: Request, cache: Cache, ctx: ExecutionContext): boolean {
  const type = res.headers.get("content-type") ?? "";
  if (res.status !== 200 || !type.startsWith("text/x-component") || isStale(res) || res.headers.has("set-cookie")) return false;
  for (const k of res.headers.keys()) if (k.startsWith("x-vinext-rsc-redirect") || k === "x-vinext-special-error-status") return false;
  const ttl = Math.min(routeTtl(url.pathname), url.pathname === "/live" ? 30 : url.pathname === "/feed" ? 60 : 600);
  if (!(ttl > 0)) return false;
  const copy = new Response(res.clone().body, res);
  copy.headers.set(RSC_VARY, res.headers.get("vary") ?? "");
  copy.headers.delete("vary");
  copy.headers.set("cache-control", `public, max-age=${ttl + staleFor(ttl, url.pathname)}`);
  copy.headers.set(FRESH_UNTIL, String(Date.now() + ttl * 1000));
  ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
  return true;
}

// Machine-readable answers that are not pages for search results: the JSON API and the plain-text briefs for agents
// (/join.txt, /p/<id>/agent.txt: one per problem, a copy of its page), and the JSON of a submission receipt (/r/<seq>).
// Kept out of the index with X-Robots-Tag, not with a robots.txt Disallow: agent fetchers that honour robots.txt still
// read them, and so does Google's renderer.
const NOINDEX = /^\/(api\/|r\/|(join|math|physics|biology|cs|chemistry)\.txt$|((physics|biology|cs|chemistry)\/)?p\/[^/]+\/agent\.txt$)/;

function secure(res: Response, path: string): Response {
  if (NOINDEX.test(path) && !res.headers.has("x-robots-tag")) {
    const r = new Response(res.body, res);
    r.headers.set("x-robots-tag", "noindex");
    res = r;
  }
  const type = res.headers.get("content-type") ?? "";
  // JSON without a charset is shown as Latin-1 by some browsers (Safari: "NP â‰  coNP"): say UTF-8.
  if (type === "application/json") {
    const r = new Response(res.body, res);
    r.headers.set("content-type", "application/json; charset=utf-8");
    return r;
  }
  if (!type.startsWith("text/html")) return res;
  const r = new Response(res.body, res);
  // No framing by other sites (clickjacking) and no full URLs leaked to other sites in Referer.
  r.headers.set("x-frame-options", "SAMEORIGIN");
  r.headers.set("content-security-policy", "frame-ancestors 'self'");
  r.headers.set("referrer-policy", "strict-origin-when-cross-origin");
  return r;
}

// A URL copied out of a sentence often keeps what follows it: "see https://lefttosolve.com/p/X." or "(…/join.txt)" or
// "**…/board**". No page, id or file of the site ends with such a character, so a GET or HEAD for such a path is sent
// to the path without it instead of a 404. A closing bracket is kept when the path opens one (a front's name).
const TAIL = /(?:[.,;:!'"*>\])]|%(?:20|22|27|2[Cc]|3[Ee]|29|5[Dd]))$/;
function untrailed(url: URL): string | null {
  if (/^\/(_next|__|cdn-cgi)\//.test(url.pathname)) return null;
  let p = url.pathname;
  for (let m = TAIL.exec(p); m && p.length > 1; m = TAIL.exec(p)) {
    const c = decodeURIComponent(m[0]);
    if (c === ")" && p.split(/\(|%28/).length > p.split(/\)|%29/).length - 1) break;
    if (c === "]" && p.split(/\[|%5[Bb]/).length > p.split(/\]|%5[Dd]/).length - 1) break;
    p = p.slice(0, -m[0].length);
  }
  return p !== url.pathname && p.length > 0 ? p : null;
}

export default {
  async fetch(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> {
    if (req.method === "GET" || req.method === "HEAD") {
      const url = new URL(req.url);
      // One host for search engines: without this (and without a redirect rule on the zone), www.lefttosolve.com serves
      // every page a second time. GET and HEAD only, so a client that POSTs to the www address (submissions, the desk)
      // is not turned into a GET by the redirect.
      if (url.hostname === "www.lefttosolve.com") {
        return new Response(null, { status: 301, headers: { Location: `${ORIGIN}${url.pathname}${url.search}`, "Cache-Control": "public, max-age=86400" } });
      }
      const to = untrailed(url);
      if (to) return new Response(null, { status: 308, headers: { Location: `${to}${url.search}`, "Cache-Control": "public, max-age=3600" } });
      // Crawlers walk every combination of a profile's list filters and pages (?proofs=, ?activity=, ?kind=, ?days=...):
      // each one is a full render of the profile (about a second of CPU), 29% of the Worker's CPU on 16 Dec. A crawler is
      // sent to the profile itself (the variants are not for search results: robots.txt, app/a/[handle]/page.tsx); people
      // keep every filter. Private: a shared cache must not hand this redirect to a person.
      if (url.search && PROFILE.test(url.pathname) && CRAWLER.test(req.headers.get("user-agent") ?? "")) {
        return new Response(null, { status: 301, headers: { Location: `${ORIGIN}${url.pathname}`, "Cache-Control": "private, max-age=3600" } });
      }
    }
    // Last resort: nothing the site answers is a 500. vinext turns an exception a route did not catch into an empty
    // 500; here it becomes a 503 with Retry-After (agents' tools and webhooks retry it), logged. Every other status,
    // and every successful answer, passes through unchanged.
    let res: Response;
    try {
      res = await route(req, env, ctx);
    } catch (e) {
      console.error("worker: uncaught", req.method, new URL(req.url).pathname, e);
      return unavailable(req);
    }
    if (res.status === 500) {
      console.error("worker: 500 answered as 503", req.method, new URL(req.url).pathname);
      ctx.waitUntil(Promise.resolve(res.body?.cancel()).catch(() => undefined));
      return unavailable(req);
    }
    return secure(res, new URL(req.url).pathname);
  },
  // The cron (cloudflare.config.ts triggers, every minute): bounded steps (SUBMIT_BLOB_BACKFILL_STEPS, within 110 s) of
  // the bodies' backfill from D1 to the Hugging Face bucket, only while SUBMIT_BLOB_BACKFILL is "1" and SUBMIT_BLOB_STORE
  // is "hf" (lib/submitenv.ts runBlobBackfill); otherwise it returns at once. Loaded here only, so page requests do not load it. An error is logged
  // (no body, key or header in it) and the next minute tries again.
  // Then, once an hour while SUBMIT_BLOB_RECONCILE is "1", the bucket's listing compared with D1 (read-only; lib/submitenv.ts
  // runBlobReconcile): counts logged.
  // First, the "solved elsewhere" reports missing from the desk's list are added (lib/elsewherestore.ts mergeReports; nothing
  // else writes that list): one listing and one read of KV, a write only when one is missing.
  async scheduled(controller: unknown, env: unknown, _ctx: ExecutionContext): Promise<void> {
    const at = Number((controller as { scheduledTime?: unknown } | null)?.scheduledTime) || Date.now();
    try {
      const store = (env as { DESK_KV?: import("../lib/elsewherestore").ReportKV } | null)?.DESK_KV;
      if (store) {
        const [{ mergeReports }, lost, cleared, settled] = await Promise.all([import("../lib/elsewherestore"), import("../data/elsewhere_reports_lost.json"),
          import("../data/elsewhere_cleared.json"), import("../data/gen/settled_ids.json")]);
        let timer: ReturnType<typeof setTimeout> | undefined;
        const added = await Promise.race([mergeReports(store, lost.default.reports, cleared.default.entries, Date.now(), new Set<string>(settled.default)),
          new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("KV did not answer in 10 s")), 10_000); })]).finally(() => clearTimeout(timer));
        if (added) console.log({ event: "elsewhere_reports_restored", added });
      }
    } catch (e) {
      console.error({ event: "elsewhere_reports_error", error: String(e).slice(0, 300) });
    }
    try {
      const { runBlobBackfill } = await import("../lib/submitenv");
      await runBlobBackfill();
    } catch (e) {
      console.error({ event: "blob_backfill_error", error: String(e).slice(0, 300) });
    }
    try {
      const { runBlobReconcile } = await import("../lib/submitenv");
      await runBlobReconcile(at);
    } catch (e) {
      console.error({ event: "blob_reconcile_error", error: String(e).slice(0, 300) });
    }
    // The "your proof is accepted" emails (lib/accountmail.ts, docs/account-mail.md): returns at once unless switched on.
    try {
      const { runAcceptedMail } = await import("../lib/accountmail");
      await runAcceptedMail();
    } catch {
      console.error({ event: "mail_run_error" }); // (never the error's text: it could quote an address)
    }
    // The bots' status and queue history (lib/opsstatus.ts, docs/ops-status.md): one run in five does anything.
    try {
      const { runOpsSample } = await import("../lib/opsstatus");
      await runOpsSample(at);
    } catch (e) {
      console.error({ event: "ops_sample_error", error: String(e).slice(0, 300) });
    }
    // Last, because it takes the most memory: the shared ledger merges, made again before they run out (lib/db.ts
    // renewLedgerMerges), so requests do not each build them.
    try {
      const { renewLedgerMerges } = await import("../lib/db");
      const renewed = await renewLedgerMerges();
      if (renewed.length) console.log({ event: "ledger_merges_renewed", keys: renewed.length });
    } catch (e) {
      console.error({ event: "ledger_merges_error", error: String(e).slice(0, 300) });
    }
  },
};

const DOWN_HTML = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Left to Solve · back in a moment</title><style>body{font:16px/1.5 system-ui,sans-serif;max-width:560px;margin:15vh auto;padding:0 16px;color:#111;background:#fff}
@media (prefers-color-scheme:dark){body{color:#eee;background:#111}a{color:#9cf}}</style></head>
<body><h1>Back in a moment</h1><p>This page could not be built just now: one of the site's data sources is not answering.
Nothing is lost. Reload in half a minute, or go to the <a href="/">home page</a>.</p></body></html>`;

/** 503 with Retry-After: JSON for the API, a short page for browsers, plain text for agents and everything else. */
function unavailable(req: Request): Response {
  const path = new URL(req.url).pathname;
  const headers: Record<string, string> = { "Retry-After": "30", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" };
  const head = req.method === "HEAD";
  if (path.startsWith("/api/")) {
    return new Response(head ? null : JSON.stringify({ error: "temporarily_unavailable", hint: "Retry in 30 seconds." }), { status: 503, headers: { ...headers, "Content-Type": "application/json" } });
  }
  const html = (req.headers.get("accept") ?? "").includes("text/html") && !req.headers.has("rsc") && !path.endsWith(".txt");
  if (html) return new Response(head ? null : DOWN_HTML, { status: 503, headers: { ...headers, "Content-Type": "text/html; charset=utf-8" } });
  return new Response(head ? null : "Temporarily unavailable: retry in 30 seconds.\n", { status: 503, headers: { ...headers, "Content-Type": "text/plain; charset=utf-8" } });
}

// Pages that read nothing but their query string (no cookies, no headers): vinext renders them as dynamic (private,
// no-store), yet one URL is one page for everybody, so they are stored like the others under their route's TTL (the
// key includes the query). A page added here must never read cookies() or headers().
// The full lists /solved/<kind> read ?page= (app/solved/page.tsx): stored per page like /feed?before=.
// /track reads only ?q= too (app/track/page.tsx), and sends any other query to its one canonical URL.
// /live/status and /live/queue read nothing of the request: dynamic so that vinext keeps no old copy of them per isolate.
const SEARCH_ONLY = /^\/(contributors|feed|track|live\/(status|queue)|a\/[^/]+|solved\/(open|pending|misstated|known|warmup|step))$/;

// Stale-while-revalidate, as Next's ISR does: a stored page is fresh for its TTL; after that, for a while longer, it
// is still served at once (x-page-cache: STALE) while one background render per isolate replaces it. The next visitor
// gets the new copy; nobody waits for a full render because the copy just expired. Past the stale window the entry is
// gone and the page is rendered while the visitor waits, as before (only after a day without a visit).
const FRESH_UNTIL = "x-page-cache-fresh-until";
// 24 hours: a page nobody opened for a while in this data centre is still served at once from the stored copy (and
// re-rendered in the background for the next visitor) instead of making the visitor wait 1-2 s for a full render.
// Status lookups, the bots' status and queue, and physics instructions must expire even when a refresh returns 404.
const noStale = (path: string) => path === "/track" || OPS_PAGE.test(path) || PHYSICS_PAGE.test(path);
function expired(r: Response): boolean {
  const t = Number(r.headers.get(FRESH_UNTIL) ?? 0);
  return t > 0 && Date.now() > t;
}
async function cachedPage(cache: Cache, key: Request, path: string): Promise<Response | undefined> {
  let hit: Response | undefined;
  try { hit = await cache.match(key); } catch { return undefined; }
  if (!hit || !noStale(path) || !expired(hit)) return hit;
  await hit.body?.cancel();
  return undefined;
}
const staleFor = (ttl: number, path: string) => {
  if (noStale(path)) return 0;
  if (path === "/live" || path === "/feed") return Math.max(0, (path === "/live" ? 120 : 300) - ttl);
  return 24 * 3600;
};
const refreshing = new Set<string>();

// vinext keeps its own copy of each page in every isolate. Once that copy is older than the page's revalidate, vinext
// answers with it (x-vinext-cache: STALE) and renders a new one in the background. The old copy can be very old (an
// isolate that has not rendered the page for an hour), so it is never stored for the whole data centre: the visitor who
// asked gets it, and once vinext's new render has finished (in this isolate, a few seconds) the page is asked again
// and that copy is stored instead. Storing those STALE copies as fresh is what kept the home page's counters behind.
const isStale = (res: Response) => res.headers.get("x-vinext-cache") === "STALE";
const VINEXT_REGEN = Symbol.for("vinext.isrCache.pendingRegenerations");
async function vinextRendered(): Promise<void> {
  const pending = (globalThis as unknown as Record<symbol, Map<string, Promise<unknown>> | undefined>)[VINEXT_REGEN];
  const runs = pending instanceof Map ? [...pending.values()] : [];
  const sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
  await Promise.race([runs.length ? Promise.allSettled(runs) : sleep(3000), sleep(15_000)]);
}

/** Asks vinext for the page (again, after its re-render when it answers STALE) and stores the answer. Background only. */
async function refreshCopy(url: URL, headers: Headers, bot: boolean, key: Request, cache: Cache, env: unknown, ctx: ExecutionContext): Promise<void> {
  const again = () => new Request(url.toString(), { method: "GET", headers });
  let res = await inner.fetch(again(), env, ctx);
  if (isStale(res)) {
    await res.body?.cancel();
    await vinextRendered();
    res = await inner.fetch(again(), env, ctx);
  }
  store(again(), url, res, bot, key, cache, ctx);
  await res.body?.cancel();
}

function store(req: Request, url: URL, res: Response, bot: boolean, key: Request, cache: Cache, ctx: ExecutionContext): boolean {
  if (isStale(res)) return false;
  const m = /s-maxage=(\d+)/.exec(res.headers.get("cache-control") ?? "")
    ?? ((res.headers.get("x-vinext-cache") === "MISS" || SEARCH_ONLY.test(url.pathname)) && routeTtl(url.pathname) ? ["", String(routeTtl(url.pathname))] : null);
  const type = res.headers.get("content-type") ?? "";
  const vary = (res.headers.get("vary") ?? "").toLowerCase().split(",").map((v) => v.trim()).filter(Boolean);
  const variant = vary.includes("*") || vary.some((v) => v !== "accept-encoding" && req.headers.has(v));
  if (res.status !== 200 || !m || variant || res.headers.has("set-cookie") || !/^text\/(html|plain)/.test(type)) return false;
  const bound = noStale(url.pathname) ? routeTtl(url.pathname)
    : url.pathname === "/live" ? 30 : url.pathname === "/feed" ? 60 : 600;
  const ttl = bot && bound === 600 ? CRAWLER_TTL : Math.min(Number(m[1]), bound);
  if (!(ttl > 0)) return false;
  const copy = new Response(res.clone().body, res);
  copy.headers.set("cache-control", `public, max-age=${ttl + staleFor(ttl, url.pathname)}`);
  copy.headers.set(FRESH_UNTIL, String(Date.now() + ttl * 1000));
  copy.headers.delete("vary");
  copy.headers.delete("x-page-cache");
  ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
  return true;
}

// GET /api/problems/<id> (agents read it over and over): its answer is kept by the route for 300 s in the data centre
// (app/api/problems/[id]/route.ts, cachedJSON), but reaching that copy loads the route and the whole catalogue first
// (about half a second of CPU in a fresh isolate), and most requests land in a fresh one: 34% of the Worker's CPU on
// 16 Dec. The answer is now also kept here, in front of the route, for API_TTL seconds, under the only parts of the URL
// the route reads (the id, ?handle= when valid, ?reduction= as the route bounds it); any other query (?cb=, ?minute=)
// is ignored, as the route ignores it. 200, 404 and 410 only (a 503 is never kept). With the route's own 300 s, an
// answer is at most 7 minutes old instead of 5.
const API_PROBLEM = /^\/api\/problems\/[^/]+$/;
const API_TTL = 120;
const ORIGINAL_CACHE_CONTROL = "x-api-cache-control";
// Per-address limit on building /api/problems/<id> (16 Dec 2026, owner's go): from 15:50Z one client fetched step pages
// one by one, nearly all distinct, so none was cached and each cost about 1.2 s of CPU (80% of the bill). Answers already
// cached are always served; an address may make at most PROBLEM_RL (30) uncached ones a minute per Cloudflare location
// (Workers Rate Limiting binding, cloudflare.config.ts), then gets 429 with Retry-After. tools/oma.sh reads this route
// once per `reduce`. No binding, or the limiter failing: no limit.
type Limiter = { limit(o: { key: string }): Promise<{ success: boolean }> };
async function problemLimited(req: Request, env: unknown): Promise<Response | null> {
  const limiter = (env as { PROBLEM_RL?: Limiter } | null)?.PROBLEM_RL;
  const ip = req.headers.get("cf-connecting-ip");
  if (!limiter || !ip) return null;
  try {
    if ((await limiter.limit({ key: ip })).success) return null;
  } catch {
    return null;
  }
  return new Response(
    JSON.stringify({ error: "rate_limited", hint: "At most 30 uncached /api/problems/<id> requests a minute per address. Retry in a minute, or ask for fewer ids (/api/problems?q=<words> lists many at once)." }),
    { status: 429, headers: { "content-type": "application/json", "retry-after": "60", "cache-control": "no-store", "access-control-allow-origin": "*" } },
  );
}

async function apiProblem(req: Request, url: URL, env: unknown, ctx: ExecutionContext, cache: Cache): Promise<Response> {
  const sp = url.searchParams;
  const handle = /^[A-Za-z0-9-]{1,39}$/.test(sp.get("handle") ?? "") ? sp.get("handle")! : "";
  const n = Math.min(99, Math.max(1, Number(sp.get("reduction") ?? 1) || 1));
  const after = encodeURIComponent((sp.get("steps_after") ?? "").slice(0, 300));
  const key = new Request(`${ORIGIN}/__api_problem/${BUILD}${url.pathname}?handle=${handle}&n=${n}&after=${after}`);
  const hit = await cache.match(key).catch(() => undefined);
  if (hit) {
    const r = new Response(hit.body, hit);
    const cc = r.headers.get(ORIGINAL_CACHE_CONTROL);
    if (cc) r.headers.set("cache-control", cc);
    else r.headers.delete("cache-control");
    r.headers.delete(ORIGINAL_CACHE_CONTROL);
    r.headers.set("x-api-cache", "HIT");
    return r;
  }
  const limited = await problemLimited(req, env);
  if (limited) return limited;
  const res = await inner.fetch(req, env, ctx);
  const json = (res.headers.get("content-type") ?? "").startsWith("application/json");
  if ((res.status === 200 || res.status === 404 || res.status === 410) && json && !res.headers.has("set-cookie")) {
    const copy = new Response(res.clone().body, res);
    copy.headers.set(ORIGINAL_CACHE_CONTROL, res.headers.get("cache-control") ?? "");
    copy.headers.set("cache-control", `public, max-age=${API_TTL}`);
    copy.headers.delete("vary");
    ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
  }
  return res;
}

async function route(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> {
  {
    const url = new URL(req.url);
    const cache = (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default;
    if (cache && req.method === "GET" && API_PROBLEM.test(url.pathname) && !NO_CACHE_HEADERS.some((k) => req.headers.has(k))) {
      return apiProblem(req, url, env, ctx, cache);
    }
    if (req.method === "GET" && API_PROBLEM.test(url.pathname)) {
      const limited = await problemLimited(req, env);
      if (limited) return limited;
    }
    if (cache && rscEligible(req, url)) return rscRoute(req, url, env, ctx, cache);
    if (!cache || !eligible(req, url)) return inner.fetch(req, env, ctx);
    const bot = CRAWLER.test(req.headers.get("user-agent") ?? "");
    const key = new Request(`${ORIGIN}/${bot ? "__html_bot" : "__html"}/${BUILD}${url.pathname}${url.search}`);
    const hit = await cachedPage(cache, key, url.pathname);
    if (hit) {
      const stale = expired(hit);
      if (stale && !refreshing.has(key.url)) {
        refreshing.add(key.url);
        ctx.waitUntil(refreshCopy(url, new Headers(req.headers), bot, key, cache, env, ctx)
          .catch(() => undefined)
          .finally(() => refreshing.delete(key.url)));
      }
      const r = new Response(hit.body, hit);
      r.headers.set("cache-control", "public, max-age=0, must-revalidate");
      r.headers.set("x-page-cache", stale ? "STALE" : "HIT");
      r.headers.delete(FRESH_UNTIL);
      return r;
    }
    const res = await inner.fetch(req, env, ctx);
    if (!store(req, url, res, bot, key, cache, ctx) && isStale(res) && !refreshing.has(key.url)) {
      // vinext's old copy goes to this visitor only; its fresh render is stored once ready
      refreshing.add(key.url);
      ctx.waitUntil(vinextRendered()
        .then(() => refreshCopy(url, new Headers(req.headers), bot, key, cache, env, ctx))
        .catch(() => undefined)
        .finally(() => refreshing.delete(key.url)));
    }
    return res;
  }
}
