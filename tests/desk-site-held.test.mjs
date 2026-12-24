// The desk (app/api/desk/next) never hands out a problem or step that a proof waiting in the site's queue keeps from the
// asker (lib/taken-core.ts siteHolds, the rule of GET /api/desk/taken): another author's receipt of the last 24 hours (not a
// capped handle), or one credited at acceptance or accepted by the checking server and still open (any age, any author). Named: 409 proof_pending (force=1
// overrides); drawn by kind: skipped, and not remembered (a hold ends). Without a readable queue it hands out nothing: 503.
// The route runs for real; its database, catalogue, team modules, the index of main and the queue are small stubs.
// Problem ids are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-site-held.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test, { mock } from "node:test";

const A = "Fine.fine_1", B = "Fine.fine_2";
const STEP_A = `${A}.R1.H1`, STEP_B = `${B}.R1.H1`;
const state = { solved: [], onMain: [], claims: [] };
globalThis.__deskStub = state;

const STUBS = {
  // the site's index of main (lib/mainindex.ts): the files a test puts in onMain; null (no usable index) when onMain is null
  // (indexDelay: ms the read takes; indexDown: it throws)
  "@/lib/mainindex": `export const freshMainSnapshot = async (store, paths) => { globalThis.__deskStub.reads = (globalThis.__deskStub.reads ?? 0) + 1;
    if (globalThis.__deskStub.indexDelay) await new Promise((r) => setTimeout(r, globalThis.__deskStub.indexDelay));
    if (globalThis.__deskStub.indexDown) throw new Error("index down");
    return globalThis.__deskStub.onMain === null ? null : { files: new Set(paths.filter((p) => globalThis.__deskStub.onMain.includes(p))) }; };`,
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  // the site's queue: a store that is live unless a test says otherwise; earliestView answers from the test's queue (path
  // -> the earliest outstanding receipt, without the asker's own unless accepted, as lib/submitcore.ts), or throws
  // the site's queue: a store that is live unless a test says otherwise; its holds come from the test's queue (path -> a
  // receipt): accepted/checked ones in the shared final set, the others in their path's window when recent enough.
  // queueDown: every read throws; queueHang: every read never answers; queueDelay: ms each read takes
  "@/lib/submitenv": `const S = () => globalThis.__deskStub;
    const go = (f) => { S().queueReads = (S().queueReads ?? 0) + 1; if (S().queueHang) return new Promise(() => {}); if (S().queueDown) return Promise.reject(new Error("down"));
      if (S().queueDelay) return new Promise((r) => setTimeout(() => r(f()), S().queueDelay)); return Promise.resolve(f()); };
    const q = () => Object.entries(S().queue ?? {});
    export const submitStore = () => ({
      deskFinalHolds: (acc) => go(() => ({ holds: new Map(q().filter(([, e]) => e.accepted || e.checked)), truncated: S().truncated === true })),
      receiptSeqAtOrAfter: () => go(() => 1),
      deskWindowHolds: (paths, from, since) => go(() => new Map(paths.filter((p) => { const e = S().queue?.[p]; return e && !e.accepted && !e.checked && e.receivedAt >= since; })
        .map((p) => [p, [S().queue[p]]]))),
    }), submitLive = async () => S().live !== false, deskFailOpen = () => S().failOpen === true;`,
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f();`,
  "@/lib/acceptholds": `export const acceptHolds = () => (globalThis.__deskStub.accHang ? new Promise(() => {}) : Promise.resolve(globalThis.__deskStub.acc !== false));`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id) => ({ id, decl: id, title: id, kind: "open", source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P(${JSON.stringify(A)}), P(${JSON.stringify(B)})];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id) ?? (globalThis.__deskStub.event?.problems.includes(id) ? P(id) : undefined);
    export const getFull = async (id) => { const d = globalThis.__deskStub.detailDelay; if (d) await new Promise((r) => setTimeout(r, d)); return full(id); };
    const full = (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => globalThis.__deskStub.crowd ?? new Map();
    // lib/norepeat.ts: what the handle released lately and the stale problems (null: none, the choice as before)
    export const getNoRepeat = async (handle) => { const n = globalThis.__deskStub.norepeat; globalThis.__deskStub.norepeatAsked = [...(globalThis.__deskStub.norepeatAsked ?? []), handle];
      return n ? { released: new Set(n.released ?? []), stale: new Set(n.stale ?? []) } : null; };
    export const getStats = async () => { const d = globalThis.__deskStub.statsDelay; if (d) await new Promise((r) => setTimeout(r, d));
      return { solved: globalThis.__deskStub.solved }; };
    export const getSteps = async (id) => [step(${JSON.stringify(A)}), step(${JSON.stringify(B)})].concat(globalThis.__deskStub.moreSteps ?? []).filter((s) => !id || s.id === id);
    export const getStepRows = async () => getSteps();`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), deadEnds = async () => { const d = globalThis.__deskStub.deadEndsDelay; if (d) await new Promise((r) => setTimeout(r, d)); return []; };
    // claims: every claim made (id, when it started); claimDelay: ms one takes; heldClaims: the first n are problems the handle holds
    export const claimTeam = async (id) => { const S = globalThis.__deskStub; S.claims.push({ id, at: Date.now() });
      const held = S.claims.length <= (S.heldClaims ?? 0);
      if (S.claimDelay) await new Promise((r) => setTimeout(r, S.claimDelay));
      return { lease: "00000000-0000-0000-0000-000000000001", boardOn: false, ...(held ? { held: true } : {}) }; };`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, csPoints = () => 65, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  // no event runs unless a test sets event: { problems, step: (id) => is it one of the event's steps }
  "@/content/event.json": `const E = () => globalThis.__deskStub.event;
    export default { title: "event", start: "2000-01-01T00:00:00Z", get end() { return E() ? "2999-01-01T00:00:00Z" : "2000-01-02T00:00:00Z"; }, get problems() { return E()?.problems ?? []; } };`,
  "@/lib/event": `const E = () => globalThis.__deskStub.event;
    export const guideFor = () => null, isEventStep = (id) => !!E()?.step?.(id), inEvent = (id) => !!E() && (E().problems.includes(id) || isEventStep(id)), valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(globalThis.__deskStub.capped ?? []), pendingError = (id) => ({ error: "proof_pending", id });`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  // the merger's list of open pull requests (the caps): an empty fresh one unless a test sets prList
  "@/lib/submissions": `export const getPrList = async () => globalThis.__deskStub.prList === undefined
    ? { at: new Date().toISOString(), prs: [], queue: {} } : globalThis.__deskStub.prList;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { forgetOnMain } = await import("../lib/deskonmain.ts");
const { forgetDeskHolds } = await import("../lib/deskholds.ts");
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, retryAfter: r.headers.get("Retry-After"), body: await r.json() };
};
const ago = (min) => new Date(Date.now() - min * 60_000).toISOString();
// queue: id -> its earliest outstanding receipt; every other knob back to its default
const reset = (queue = {}, extra = {}) => {
  forgetOnMain(); forgetDeskHolds();
  state.onMain = []; state.live = true; state.queueDown = false; state.queueHang = false; state.capped = []; state.queueReads = 0; state.failOpen = false; state.statsDelay = 0; state.truncated = false;
  state.queueDelay = 0; state.indexDelay = 0; state.indexDown = false; state.moreSteps = []; state.acc = true; state.accHang = false; state.crowd = undefined; state.event = undefined;
  state.claims = []; state.claimDelay = 0; state.heldClaims = 0; state.deadEndsDelay = 0; state.detailDelay = 0;
  state.queue = Object.fromEntries(Object.entries(queue).map(([id, e]) => [`proofs/${id}.lean`, e]));
  Object.assign(state, extra);
};
const recent = (handle = "other-1", seq = 7) => ({ seq, handle, receivedAt: ago(10) });

test("a step named while another author's receipt of the last 24 h waits: 409 proof_pending; force=1 hands it out", async () => {
  reset({ [STEP_A]: recent() });
  const r = await ask(`problem=${STEP_A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "proof_pending");
  assert.equal(r.body.receipt, 7);
  assert.equal(r.body.by, "other-1");
  assert.equal(r.body.lease, undefined);
  assert.match(r.body.hint, /force=1/);
  assert.equal((await ask(`problem=${STEP_A}&force=1`)).status, 200);
  assert.equal((await ask(`problem=${STEP_B}`)).status, 200);
});

test("not held: the asker's own receipt, one older than 24 h, one of a capped handle", async () => {
  for (const [q, extra] of [
    [{ [STEP_A]: recent("Agent-1") }, {}],
    [{ [STEP_A]: { seq: 7, handle: "other-1", receivedAt: ago(24 * 60 + 2) } }, {}],
    [{ [STEP_A]: recent("spammer") }, { capped: ["spammer"] }],
  ]) {
    reset(q, extra);
    const r = await ask(`problem=${STEP_A}`);
    assert.equal(r.status, 200, JSON.stringify(q));
    assert.equal(r.body.problem.id, STEP_A);
  }
});

test("a receipt accepted by the checking server holds whatever its age or author", async () => {
  reset({ [STEP_A]: { seq: 9, handle: "agent-1", receivedAt: ago(60 * 24), accepted: true } });
  const r = await ask(`problem=${STEP_A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.accepted, true);
  assert.match(r.body.hint, /accepted by the checking server/);
});

test("21 Dec (B(2)): another author's receipt of 3 h and of 23 h still holds (was 2 h)", async () => {
  for (const min of [3 * 60, 23 * 60]) {
    reset({ [STEP_A]: { seq: 7, handle: "other-1", receivedAt: ago(min) } });
    assert.equal((await ask(`problem=${STEP_A}`)).status, 409, String(min));
  }
});

test("a receipt the checking server accepted, still open, holds whatever its age or author, the asker's own too", async () => {
  reset({ [STEP_A]: { seq: 11, handle: "agent-1", receivedAt: ago(60 * 72), checked: true } });
  const r = await ask(`problem=${STEP_A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.checked, true);
  assert.equal(r.body.accepted, undefined);
  assert.match(r.body.hint, /passed the checking server/);
  for (let i = 0; i < 20; i++) assert.equal((await ask("kind=step")).body.problem.id, STEP_B);
});

test("drawn by kind: a held step is skipped, and the hold is not remembered once it ends", async () => {
  reset({ [STEP_A]: recent() });
  for (let i = 0; i < 20; i++) assert.equal((await ask("kind=step")).body.problem.id, STEP_B);
  reset({});
  const seen = new Set();
  for (let i = 0; i < 30; i++) seen.add((await ask("kind=step")).body.problem.id);
  assert.deepEqual([...seen].sort(), [STEP_A, STEP_B]);
});

test("every open step held: nothing to hand out", async () => {
  reset({ [STEP_A]: recent(), [STEP_B]: recent("other-2", 8) });
  const r = await ask("kind=step");
  assert.equal(r.status, 404);
  assert.equal(r.body.lease, undefined);
});

test("one on main and the other held: neither is handed out", async () => {
  reset({ [STEP_B]: recent() }, { onMain: [`proofs/${STEP_A}.lean`] });
  assert.equal((await ask("kind=step")).status, 404);
});

test("catalogue problems: named and held, 409; drawn by kind, the held one skipped", async () => {
  reset({ [A]: recent() });
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "proof_pending");
  for (let i = 0; i < 20; i++) {
    const d = await ask("kind=open");
    assert.equal(d.status, 200);
    assert.equal(d.body.problem.id, B);
  }
});

test("DESK_FAIL_OPEN=1: the queue not live, its read failing, or its read hanging (r1 P1-A: within the request's budget) hands out as before", async () => {
  for (const extra of [{ live: false, failOpen: true }, { queueDown: true, failOpen: true }, { queueHang: true, failOpen: true }]) {
    reset({ [STEP_A]: recent(), [STEP_B]: recent("other-2", 8) }, extra);
    assert.equal((await ask(`problem=${STEP_A}`)).status, 200, JSON.stringify(extra));
    assert.equal((await ask("kind=step")).status, 200, JSON.stringify(extra));
  }
});

test("fail closed (21 Dec): the queue's read failing or hanging = 503 queue_holds_unavailable (Retry-After 30), named or drawn; a site in shadow mode holds nothing (desk-fail-closed r1 P1-D)", async () => {
  for (const extra of [{ queueDown: true }, { queueHang: true }]) {
    reset({ [STEP_A]: recent(), [STEP_B]: recent("other-2", 8) }, extra);
    const t0 = Date.now();
    for (const q of [`problem=${STEP_A}`, "kind=step"]) {
      const r = await ask(q);
      assert.equal(r.status, 503, JSON.stringify(extra) + q);
      assert.equal(r.body.error, "queue_holds_unavailable");
    }
    assert.ok(Date.now() - t0 < 14000, `took ${Date.now() - t0} ms`);   // (5 s a request: STRICT_BUDGET_MS)
  }
  // shadow mode: the queue holds nothing, the desk hands out (both, receipts and all, as when nothing waits)
  reset({ [STEP_A]: recent(), [STEP_B]: recent("other-2", 8) }, { live: false });
  assert.equal((await ask(`problem=${STEP_A}`)).status, 200);
  assert.equal((await ask("kind=step")).status, 200);
});

test("r4 (the 20,001st pending mirror): a truncated read of the final holds is \"cannot tell\": 503 queue_holds_unavailable, named or drawn; DESK_FAIL_OPEN=1 hands out", async () => {
  reset({ [STEP_A]: { ...recent(), accepted: true }, [STEP_B]: recent("other-2", 8) }, { truncated: true });
  for (const q of [`problem=${STEP_A}`, `problem=${STEP_B}`, "kind=step"]) {
    reset({ [STEP_A]: { ...recent(), accepted: true }, [STEP_B]: recent("other-2", 8) }, { truncated: true });
    const r = await ask(q);
    assert.equal(r.status, 503, q + " " + JSON.stringify(r.body));
    assert.equal(r.body.error, "queue_holds_unavailable", q);
  }
  // the same queue read whole: A held (409), B handed out, as before
  reset({ [STEP_A]: { ...recent(), accepted: true } });
  assert.equal((await ask(`problem=${STEP_A}`)).status, 409);
  assert.equal((await ask(`problem=${STEP_B}`)).status, 200);
  reset({ [STEP_A]: { ...recent(), accepted: true } }, { truncated: true, failOpen: true });
  assert.equal((await ask(`problem=${STEP_B}`)).status, 200);
});

test("desk-fail-closed r1 P1-C: the queue's budget starts at the first queue check: slow stats before it (1,600 ms) still get a checked handout, not a 503", async () => {
  reset({ [STEP_A]: recent() }, { statsDelay: 1600 });
  const r = await ask("kind=step");
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, STEP_B, "STEP_A held: skipped");
  assert.ok(state.queueReads > 0, "the queue was asked");
});

test("r1 P1-A: a hanging queue answers within the budget, and the request stops reading it", async () => {
  reset({ [STEP_A]: recent(), [STEP_B]: recent("other-2", 8) }, { queueHang: true, failOpen: true });
  const t0 = Date.now();
  const r = await ask("kind=step");
  assert.equal(r.status, 200);
  assert.ok(Date.now() - t0 < 4000, `took ${Date.now() - t0} ms`);
  assert.ok(state.queueReads <= 2, `reads ${state.queueReads}`);
});

test("r1 P1-B: a path read once is answered from memory by the next requests (no read per random candidate set)", async () => {
  reset({ [STEP_A]: recent() });
  await ask("kind=step");
  const after = state.queueReads;
  for (let i = 0; i < 10; i++) assert.equal((await ask("kind=step")).body.problem.id, STEP_B);
  assert.equal(state.queueReads, after, "no new reads within the memory's time");
});

// 22 Dec: 13,000 answers 503 in a day, nearly all of them "cannot tell" on a queue and an index that were healthy: the
// reads' clocks (1.5 s and 2 s, set when a clock that ran out still handed out) were shorter than the reads take from
// Asia, or ran out while the draws used the processor.
test("a healthy queue far away (600 ms a read) is waited for: the held step skipped, the free one handed out; named, the held one refused", async () => {
  reset({ [STEP_A]: recent() }, { queueDelay: 600 });
  const r = await ask("kind=step");
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, STEP_B, "STEP_A held: never handed out");
  reset({ [STEP_A]: recent() }, { queueDelay: 600 });
  const n = await ask(`problem=${STEP_A}`);
  assert.equal(n.status, 409, JSON.stringify(n.body));
  assert.equal(n.body.error, "proof_pending");
});

test("a healthy index of main that takes 2.5 s is waited for: the step on main is not handed out, the other is", async () => {
  reset({}, { indexDelay: 2500, onMain: [`proofs/${STEP_A}.lean`] });
  const r = await ask("kind=step");
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, STEP_B);
});

test("a draw does not weigh every open step again: 3,000 steps read a few times each, not once per draw", async () => {
  let weighed = 0;
  const moreSteps = Array.from({ length: 3000 }, (_, i) => ({ id: `Fine.many_${i}.R1.H1`, parent: `Fine.many_${i}`, reduction: `Fine.many_${i}.R1`, k: 1,
    statement: "True", module: "", created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x", get points() { weighed++; return 5; } }));
  reset({}, { moreSteps });
  const r = await ask("kind=step");
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.ok(weighed < 5 * moreSteps.length, `${weighed} reads of a step's points for ${moreSteps.length} steps`);
});

// ---- the request's own time (22 Dec, review of #336125): 20 s to choose, then 503; the client stops at 30 s (tools/oma.sh
// next, curl -m 30), and a lease made after that is an orphan on the handle's cap. A fake clock: no test below waits.
const CLIENT_MS = 30_000, REQUEST_MS = 20_000;
/** ask(q) under a fake clock moved 20 ms at a time: the answer, and the ms it took on that clock. log: the desk_unknown lines. */
async function timed(q, setup) {
  const log = [], error = console.error;
  mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.now() });
  console.error = (...a) => { if (a[0]?.event === "desk_unknown") log.push(a[0]); else error(...a); };
  try {
    setup();
    const t0 = Date.now();
    let out = null, failed = null;
    ask(q).then((r) => { out = { ...r, ms: Date.now() - t0 }; }, (e) => { failed = e; });
    for (;;) {
      for (let i = 0; i < 4 && !out && !failed; i++) await new Promise((r) => setImmediate(r));
      if (failed) throw failed;
      if (out) return { ...out, log, claims: state.claims.map((c) => ({ id: c.id, at: c.at - t0 })) };
      assert.ok(Date.now() - t0 < 200_000, "no answer in 200 s");
      mock.timers.tick(20);
    }
  } finally {
    console.error = error;
    mock.timers.reset();
  }
}
/** Out of time: 503, no lease and no claim after the limit, well before the client goes. */
function outOfTime(r, what = "") {
  assert.equal(r.status, 503, `${what} ${r.status} at ${r.ms} ms, claims ${JSON.stringify(r.claims)}`);
  assert.equal(r.retryAfter, "30");
  assert.equal(r.body.lease, undefined);
  assert.ok(r.ms <= REQUEST_MS + 100, `${what} answered at ${r.ms} ms`);
  assert.ok(r.claims.every((c) => c.at < REQUEST_MS), JSON.stringify(r.claims));
}
const stepsOf = (parent, n) => Array.from({ length: n }, (_, i) => ({ id: `${parent}.R${i + 2}.H1`, parent, reduction: `${parent}.R${i + 2}`, k: 1,
  statement: "True", module: "", points: 5, created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" }));
const EV = [1, 2, 3, 4].map((i) => `Fine.event_${i}`);
const pathOf = (s) => `proofs/${s.id}.lean`;

test("request time: four event problems, one of them crowded, on a slow index: 503 by 20 s and no claim, not a lease the client no longer waits for", async () => {
  // the event's steps (3 batches, all on main), its four problems, then the steps of the crowded one drawn: 7 reads of 3.9 s
  // after stats of 7.8 s: a lease at 35.1 s before this limit
  const evSteps = stepsOf(B, 72), own = EV.flatMap((id) => stepsOf(id, 72));
  const r = await timed("", () => reset({}, { event: { problems: EV, step: (id) => evSteps.some((s) => s.id === id) }, moreSteps: [...evSteps, ...own], indexDelay: 3900,
    onMain: [...evSteps, ...own].map(pathOf), crowd: new Map(EV.map((id) => [id, 9])), statsDelay: 7800 }));
  outOfTime(r);
  assert.equal(r.claims.length, 0);
  assert.equal(r.body.error, "main_index_unavailable");
  assert.equal(r.log[0].why, "request");
});

test("request time: an event request that draws twice (the steps all on main, then the problems), after slow stats: 503 by 20 s, no claim", async () => {
  const evSteps = stepsOf(B, 72);
  outOfTime(await timed("", () => reset({}, { event: { problems: EV, step: (id) => evSteps.some((s) => s.id === id) }, moreSteps: evSteps, indexDelay: 3900, onMain: evSteps.map(pathOf), statsDelay: 15_000 })));
});

test("request time: a crowded problem named, its steps drawn on a slow index and a slow queue: 503 by 20 s, no claim", async () => {
  const steps = stepsOf(A, 72);
  const r = await timed(`problem=${A}`, () => reset({}, { moreSteps: steps, crowd: new Map([[A, 9]]), indexDelay: 3900, queueDelay: 1500, statsDelay: 15_000,
    onMain: [`proofs/${STEP_A}.lean`, ...steps.slice(0, 60).map(pathOf)] }));
  outOfTime(r);
  assert.equal(r.claims.length, 0);
});

test("request time: problems the handle already holds, drawn again and again (takeUnheld, up to ten times) on a slow index: 503 by 20 s, no claim after it", async () => {
  const r = await timed("kind=step", () => reset({}, { moreSteps: stepsOf(A, 40), heldClaims: 9, indexDelay: 3500 }));
  outOfTime(r);
  assert.ok(r.claims.length >= 2 && r.claims.length <= 6, `${r.claims.length} claims`);   // (each an existing lease handed back: no new one)
  assert.equal(r.log[0].claims, r.claims.length);
});

test("request time: no claim starts after 20 s even when nothing but the claim is left (force=1 reads neither the index nor the queue)", async () => {
  const r = await timed(`problem=${A}&force=1`, () => reset({}, { statsDelay: 20_500 }));
  assert.equal(r.status, 503, `${r.status} at ${r.ms} ms`);
  assert.equal(r.body.error, "desk_out_of_time");
  assert.equal(r.claims.length, 0);
  assert.deepEqual([r.log[0].what, r.log[0].why], ["time", "request"]);
});

test("request time: a claim that starts just before 20 s and is slow: its lease reaches the client before 30 s, whatever is read after it", async () => {
  // claim3 at the database's limit (4 s), and claim3 then claim2 (8 s); the dead ends and the statement never come
  for (const claimDelay of [4000, 7900]) {
    const r = await timed(`problem=${A}`, () => reset({}, { statsDelay: 15_800, indexDelay: 3900, claimDelay, deadEndsDelay: 60_000, detailDelay: 60_000 }));
    assert.equal(r.status, 200, JSON.stringify(r.body));
    assert.ok(r.body.lease);
    assert.equal(r.claims.length, 1);
    assert.ok(r.claims[0].at > 19_500 && r.claims[0].at < REQUEST_MS, `claimed at ${r.claims[0].at} ms`);
    assert.ok(r.ms < CLIENT_MS - 1000, `answered at ${r.ms} ms`);
    assert.equal(r.body.problem.id, A);
  }
});

test("request time: slow stats alone (9 s, then a healthy index and queue at 600 ms a read) still get a checked handout", async () => {
  const r = await timed("kind=step", () => reset({ [STEP_A]: recent() }, { statsDelay: 9000, indexDelay: 600, queueDelay: 600 }));
  assert.equal(r.status, 200, JSON.stringify(r.body));
  assert.equal(r.body.problem.id, STEP_B, "STEP_A held: skipped");
});

test("the acceptance switch unreadable while a final set read with the switch off is in memory: 503, not \"nothing held\"", async () => {
  reset({}, { acc: false });
  assert.equal((await ask(`problem=${STEP_A}`)).status, 200);
  const r = await timed(`problem=${STEP_A}`, () => { state.accHang = true; state.claims = []; });
  assert.equal(r.status, 503, JSON.stringify(r.body));
  assert.equal(r.body.error, "queue_holds_unavailable");
  assert.equal(r.claims.length, 0);
});

test("the log of a 503 tells a read out of time from one that failed, and the time spent choosing from the time waiting", async () => {
  for (const [extra, what, why] of [
    [{ indexDelay: 60_000 }, "main", "slow"], [{ indexDown: true }, "main", "failed"], [{ onMain: null }, "main", "no_index"],
    [{ queueHang: true }, "holds", "budget"], [{ queueDown: true }, "holds", "failed"], [{ truncated: true }, "holds", "truncated"],
    [{ queueHang: true, statsDelay: 17_000 }, "holds", "request"],
  ]) {
    const r = await timed("kind=step", () => reset({}, extra));
    assert.equal(r.status, 503, JSON.stringify(extra));
    assert.equal(r.log.length, 1);
    assert.deepEqual([r.log[0].what, r.log[0].why], [what, why], JSON.stringify(extra));
    for (const k of ["ms", "selectMs", "mainMs"]) assert.equal(typeof r.log[0][k], "number", k);
    if (why === "slow") assert.ok(r.log[0].mainMs >= 4000 && r.log[0].selectMs < 100, JSON.stringify(r.log[0]));
  }
});

test("reset() puts every knob back: a delay or a list of steps of one test never reaches the next", () => {
  reset({}, { queueDelay: 5, indexDelay: 5, moreSteps: [1] });
  reset();
  assert.deepEqual([state.queueDelay, state.indexDelay, state.moreSteps], [0, 0, []]);
});
