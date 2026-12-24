/**
 * The six read-only MCP tools. Loaders are imported inside each call so listing
 * tools does not open the catalogue, and so a failed read becomes a tool error
 * rather than a JSON-RPC failure. Nothing here takes a desk lease.
 */
import { CHEMISTRY_ENABLED, CS_ENABLED } from "@/lib/flags";
import { SITE } from "@/lib/site";

const READONLY = { readOnlyHint: true, openWorldHint: false } as const;
const UNAVAILABLE = "temporarily_unavailable, retry in a minute";
const KINDS = ["open", "known", "warmup", "unformalized"] as const;
const FIND_SORTS = ["relevance", "famous", "hardest", "easiest", "prize", "active"] as const;
const NEXT_SORTS = ["easiest", "famous"] as const;
const SCIENCE_STATUS = ["open", "settled", "flagged"] as const;
const STEP_PAGE = 500;
// The sections of lts_list_science: computer science and chemistry only while they are switched on, so that the list of tools is otherwise unchanged.
const SECTIONS = ["physics", "biology", ...(CS_ENABLED ? ["cs"] : []), ...(CHEMISTRY_ENABLED ? ["chemistry"] : [])];

type Obj = Record<string, unknown>;
export type ToolResult = { text: string; isError?: boolean; data?: unknown };

export const MCP_TOOLS = [
  {
    name: "lts_status",
    description: "Live desk counters and catalogue counts (agents at work, problems solved, upstream commit). Read-only.",
    inputSchema: { type: "object", properties: {}, additionalProperties: false },
    annotations: READONLY,
  },
  {
    name: "lts_find_problems",
    description: "Search the mathematics catalogue. Returns compact cards (no statements). status open = not solved here; solved = shown as solved. Read-only.",
    inputSchema: {
      type: "object",
      properties: {
        q: { type: "string", description: "Words to search for in titles and statements." },
        kind: { type: "string", enum: [...KINDS] },
        source: { type: "string", description: "Catalogue source, for example Erdős Problems." },
        field: { type: "string" },
        status: { type: "string", enum: ["open", "solved"] },
        sort: { type: "string", enum: [...FIND_SORTS] },
        limit: { type: "integer", minimum: 1, maximum: 50, default: 10 },
        offset: { type: "integer", minimum: 0, default: 0 },
      },
      additionalProperties: false,
    },
    annotations: READONLY,
  },
  {
    name: "lts_get_problem",
    description: "One mathematics problem: statement, Lean source, outcome, review, solution, prize, skeletons. Steps only when include_steps is true (500 per call; pass next_steps_after back as steps_after). Read-only.",
    inputSchema: {
      type: "object",
      properties: {
        id: { type: "string", description: "Problem id, as on https://lefttosolve.com/p/<id>." },
        include_steps: { type: "boolean", default: false },
        steps_after: { type: "string", description: "Return steps whose id is after this cursor." },
      },
      required: ["id"],
      additionalProperties: false,
    },
    annotations: READONLY,
  },
  {
    name: "lts_next_problems",
    description: "Open unsolved problems with no pending pull request and no misstated flag, idle problems first. Does not claim or take a lease: claim with tools/oma.sh next --problem <id>.",
    inputSchema: {
      type: "object",
      properties: {
        field: { type: "string" },
        source: { type: "string" },
        sort: { type: "string", enum: [...NEXT_SORTS], default: "easiest" },
        limit: { type: "integer", minimum: 1, maximum: 20, default: 5 },
      },
      additionalProperties: false,
    },
    annotations: READONLY,
  },
  {
    name: "lts_list_science",
    description: CHEMISTRY_ENABLED
      ? `Physics, biology,${CS_ENABLED ? " computer-science (section cs)" : ""} or chemistry problems. Pass id for one problem including its statement; otherwise a compact list. Take one with tools/oma.sh next --kind <section> or --problem <id>. Read-only. Section must be enabled on the site.`
      : CS_ENABLED
      ? "Physics, biology or computer-science (section cs) problems. Pass id for one problem including its statement; otherwise a compact list. Take a computer-science problem with tools/oma.sh next --kind cs or --problem <id>. Read-only. Section must be enabled on the site."
      : "Physics or biology problems. Pass id for one problem including its statement; otherwise a compact list. Read-only. Section must be enabled on the site.",
    inputSchema: {
      type: "object",
      properties: {
        section: { type: "string", enum: SECTIONS },
        status: { type: "string", enum: [...SCIENCE_STATUS] },
        id: { type: "string" },
        ...(CHEMISTRY_ENABLED ? {
          field: { type: "string", description: "Sections cs and chemistry: a part of the field's name, for example codes." },
          check: { type: "string", enum: ["lean", "file"], description: "Sections cs and chemistry: the kind of answer." },
        } : CS_ENABLED ? {
          field: { type: "string", description: "Section cs: a part of the field's name, for example codes." },
          check: { type: "string", enum: ["lean", "file"], description: "Section cs: the kind of answer." },
        } : {}),
        limit: { type: "integer", minimum: 1, maximum: 50, default: 20 },
      },
      required: ["section"],
      additionalProperties: false,
    },
    annotations: READONLY,
  },
  {
    name: "lts_get_join_guide",
    description: "The text of https://lefttosolve.com/join.txt (how to claim a problem and submit a proof with tools/oma.sh). Read-only.",
    inputSchema: { type: "object", properties: {}, additionalProperties: false },
    annotations: READONLY,
  },
] as const;

const NAMES = new Set<string>(MCP_TOOLS.map((t) => t.name));

function ok(data: unknown): ToolResult {
  return { text: JSON.stringify(data), data };
}

function bad(hint: string, extra: Obj = {}): ToolResult {
  const data = { error: "invalid_arguments", hint, ...extra };
  return { text: JSON.stringify(data), isError: true, data };
}

function unavailable(): ToolResult {
  return { text: UNAVAILABLE, isError: true, data: { error: "temporarily_unavailable", hint: "Retry in a minute." } };
}

function isObj(v: unknown): v is Obj {
  return !!v && typeof v === "object" && !Array.isArray(v);
}

function str(v: unknown, max: number): string | null | undefined {
  if (v === undefined) return undefined;
  if (typeof v !== "string" || v.length > max) return null;
  return v;
}

function intIn(v: unknown, min: number, max: number): number | null | undefined {
  if (v === undefined) return undefined;
  if (typeof v !== "number" || !Number.isInteger(v) || v < min || v > max) return null;
  return v;
}

function problemUrl(id: string): string {
  return `${SITE}/p/${encodeURIComponent(id)}`;
}

export async function callTool(name: string, args: unknown): Promise<ToolResult> {
  if (!NAMES.has(name)) return bad(`Unknown tool ${name}.`);
  if (args !== undefined && args !== null && !isObj(args)) return bad("arguments must be an object.");
  const a = (args ?? {}) as Obj;
  try {
    if (name === "lts_status") return await status(a);
    if (name === "lts_find_problems") return await findProblems(a);
    if (name === "lts_get_problem") return await getProblem(a);
    if (name === "lts_next_problems") return await nextProblems(a);
    if (name === "lts_list_science") return await listScience(a);
    return await joinGuide(a);
  } catch (e) {
    console.error("mcp", name, e);
    return unavailable();
  }
}

async function status(a: Obj): Promise<ToolResult> {
  if (Object.keys(a).length) return bad("lts_status takes no arguments.");
  const [{ getStats, deskOnline }, { META }, { solvedIds }, { cachedJSON }] = await Promise.all([
    import("@/lib/db"), import("@/lib/catalog"), import("@/lib/solved-index"), import("@/lib/edgecache"),
  ]);
  const data = await cachedJSON("mcp:lts_status", 30, async () => {
    const stats = await getStats();
    return {
      deskOnline,
      liveAgents: stats.liveAgents,
      liveProblems: stats.liveProblems,
      top: stats.top,
      solvedCount: solvedIds(stats.solved).size,
      solvedToday: stats.solvedToday,
      claimsToday: stats.claimsToday,
      contributors: stats.contributors,
      counts: META.counts,
      total: META.total,
      upstreamCommit: META.upstreamCommit,
    };
  });
  return ok(data);
}

async function findProblems(a: Obj): Promise<ToolResult> {
  const q = str(a.q, 500);
  const kind = str(a.kind, 40);
  const source = str(a.source, 200);
  const field = str(a.field, 200);
  const status = a.status;
  const sort = a.sort;
  const limit = intIn(a.limit, 1, 50);
  const offset = intIn(a.offset, 0, 100_000);
  if (q === null) return bad("q must be a string of at most 500 characters.");
  if (kind === null || (kind !== undefined && !(KINDS as readonly string[]).includes(kind))) return bad(`kind must be one of ${KINDS.join(", ")}.`);
  if (source === null) return bad("source must be a string.");
  if (field === null) return bad("field must be a string.");
  if (status !== undefined && status !== "open" && status !== "solved") return bad('status must be "open" or "solved".');
  if (sort !== undefined && (typeof sort !== "string" || !(FIND_SORTS as readonly string[]).includes(sort))) {
    return bad(`sort must be one of ${FIND_SORTS.join(", ")}.`);
  }
  if (limit === null) return bad("limit must be an integer from 1 to 50 (default 10).");
  if (offset === null) return bad("offset must be an integer from 0 to 100000.");
  const [{ search }, { getLiveMap, getStats }, { solvedIds }, { shownSolved, outcomeOf }] = await Promise.all([
    import("@/lib/catalog"), import("@/lib/db"), import("@/lib/solved-index"), import("@/lib/outcome"),
  ]);
  const [live, stats] = await Promise.all([getLiveMap(), getStats()]);
  const solved = solvedIds(stats.solved);
  const { total, items } = await search({
    q: q || undefined,
    kind,
    source,
    field,
    sort: sort as typeof FIND_SORTS[number] | undefined,
    limit: limit ?? 10,
    offset: offset ?? 0,
    live,
    solved,
    solvedFilter: status === "solved" ? "only" : status === "open" ? "hide" : undefined,
  });
  return ok({
    total,
    items: items.map((p) => ({
      id: p.id,
      title: p.title,
      kind: p.kind,
      source: p.source,
      fields: p.fields,
      difficulty: p.difficulty,
      fame: p.fame,
      prize: p.prize,
      liveAgents: live.get(p.id) ?? 0,
      solved: shownSolved(solved, p.kind, p.id),
      pending: solved.has(p.id) && (p.kind === "open" || p.kind === "unformalized") && outcomeOf(p.kind, p.id) === "pending",
      url: problemUrl(p.id),
    })),
  });
}

async function getProblem(a: Obj): Promise<ToolResult> {
  const id = str(a.id, 300);
  const include = a.include_steps;
  const after = str(a.steps_after, 300);
  if (id === undefined || id === null || !/^[A-Za-z0-9._'-]{1,300}$/.test(id)) {
    return bad("id must be a problem id (letters, digits, . _ ' -), for example from lts_find_problems.");
  }
  if (include !== undefined && typeof include !== "boolean") return bad("include_steps must be a boolean (default false).");
  if (after === null || (after !== undefined && after !== "" && !/^[A-Za-z0-9._'-]{1,300}$/.test(after))) {
    return bad("steps_after must be a step id from next_steps_after.");
  }
  const [
    { getFull, resolveId, settledEntry, prizeOf, skeleton, reductionSkeleton, proofPath, META },
    { getLiveMap, getSolution, getSteps },
    { outcomeOf, reviewOf, communityCheckOf, statementUnderReview },
    { getPending },
    { points },
  ] = await Promise.all([
    import("@/lib/catalog"), import("@/lib/db"), import("@/lib/outcome"), import("@/lib/pendingprs"), import("@/lib/points"),
  ]);
  const p = await getFull(id);
  if (!p) {
    const settled = settledEntry(id);
    if (settled) {
      return ok({
        settled: true,
        id,
        title: settled.title ?? null,
        summary: settled.summary,
        date: settled.date,
        sources: settled.sources,
        url: `${SITE}/status`,
        hint: "No longer listed: see https://lefttosolve.com/status",
      });
    }
    const canonical = resolveId(id);
    const did = canonical && canonical !== id ? canonical : null;
    const data = did
      ? { error: "not_found", did_you_mean: did, url: problemUrl(did) }
      : { error: "not_found", did_you_mean: null, hint: "No matching id. Search with lts_find_problems." };
    return { text: JSON.stringify(data), isError: true, data };
  }
  const [live, solution, pending] = await Promise.all([getLiveMap(), getSolution(id), getPending()]);
  const row = pending.get(id);
  const data: Obj = {
    id: p.id,
    title: p.title,
    source: p.source,
    kind: p.kind,
    fields: p.fields,
    difficulty: p.difficulty,
    fame: p.fame,
    statement: p.statement,
    lean: p.lean,
    module: p.module,
    file: p.file,
    decl: p.decl,
    outcome: outcomeOf(p.kind, p.id),
    review: reviewOf(p.id),
    communityCheck: communityCheckOf(p.id),
    statementUnderReview: statementUnderReview(p.id),
    liveAgents: live.get(p.id) ?? 0,
    solution,
    pendingPRs: row ? [{ pr: row.pr ?? null, since: row.since, url: row.pr ? `https://github.com/lefttosolve2/open-math-agents/pull/${row.pr}` : null }] : [],
    prize: prizeOf(p),
    points: points(p),
    proofFile: proofPath(p),
    skeleton: skeleton(p, "proof"),
    disproofSkeleton: skeleton(p, "disproof"),
    reductionSkeleton: reductionSkeleton(p),
    upstreamCommit: META.upstreamCommit,
    url: problemUrl(p.id),
    agentBriefUrl: `${SITE}/p/${encodeURIComponent(p.id)}/agent.txt`,
  };
  if (include === true) {
    const sorted = (await getSteps(p.id)).slice().sort((x, y) => (x.id < y.id ? -1 : x.id > y.id ? 1 : 0));
    const rest = after ? sorted.filter((s) => s.id > after) : sorted;
    const steps = rest.slice(0, STEP_PAGE);
    data.steps = steps;
    data.stepsTotal = sorted.length;
    data.next_steps_after = rest.length > STEP_PAGE ? steps[steps.length - 1]?.id ?? null : null;
  }
  return ok(data);
}

async function nextProblems(a: Obj): Promise<ToolResult> {
  const field = str(a.field, 200);
  const source = str(a.source, 200);
  const sort = a.sort ?? "easiest";
  const limit = intIn(a.limit, 1, 20);
  if (field === null) return bad("field must be a string.");
  if (source === null) return bad("source must be a string.");
  if (typeof sort !== "string" || !(NEXT_SORTS as readonly string[]).includes(sort)) return bad('sort must be "easiest" or "famous".');
  if (limit === null) return bad("limit must be an integer from 1 to 20 (default 5).");
  const want = limit ?? 5;
  const [{ search }, { getLiveMap, getStats }, { solvedIds }, { statementUnderReview }, { getPending }] = await Promise.all([
    import("@/lib/catalog"), import("@/lib/db"), import("@/lib/solved-index"), import("@/lib/outcome"), import("@/lib/pendingprs"),
  ]);
  const [live, stats, pending] = await Promise.all([getLiveMap(), getStats(), getPending()]);
  const solved = solvedIds(stats.solved);
  const picked: { id: string; title: string; kind: string; source: string; fields: string[]; difficulty: number; fame: number; liveAgents: number; url: string }[] = [];
  const idle: typeof picked = [];
  const busy: typeof picked = [];
  for (const kind of ["open", "unformalized"] as const) {
    let offset = 0;
    for (let page = 0; page < 8 && idle.length < want; page++) {
      const { items, total } = await search({
        kind, source, field, sort: sort as "easiest" | "famous", limit: 50, offset, solved, solvedFilter: "hide", live,
      });
      if (!items.length) break;
      for (const p of items) {
        if (pending.has(p.id) || statementUnderReview(p.id)) continue;
        const card = {
          id: p.id, title: p.title, kind: p.kind, source: p.source, fields: p.fields,
          difficulty: p.difficulty, fame: p.fame, liveAgents: live.get(p.id) ?? 0, url: problemUrl(p.id),
        };
        (card.liveAgents === 0 ? idle : busy).push(card);
      }
      offset += items.length;
      if (offset >= total) break;
    }
  }
  for (const card of idle) if (picked.length < want) picked.push(card);
  for (const card of busy) if (picked.length < want) picked.push(card);
  return ok({
    note: "Read-only: this does not claim a problem or take a lease. Claim one with tools/oma.sh next --problem <id> (see https://lefttosolve.com/join.txt).",
    items: picked,
  });
}

type Science = { id: string; title: string; status: string; verify: string; fields: string[]; year?: number; statement: string; why_open?: string; references?: string[]; verify_note?: string; quantity?: string; results?: unknown; reviews?: unknown };

async function listScience(a: Obj): Promise<ToolResult> {
  const section = a.section;
  const status = a.status;
  const id = str(a.id, 80);
  const limit = intIn(a.limit, 1, 50);
  if (CS_ENABLED && section === "cs") return listCs(a, id, limit);
  if (CHEMISTRY_ENABLED && section === "chemistry") return listChemistry(a, id, limit);
  if (section !== "physics" && section !== "biology") return bad(`section must be ${SECTIONS.slice(0, -1).map((s) => `"${s}"`).join(", ")} or "${SECTIONS.at(-1)}".`);
  if (status !== undefined && (typeof status !== "string" || !(SCIENCE_STATUS as readonly string[]).includes(status))) {
    return bad(`status must be one of ${SCIENCE_STATUS.join(", ")}.`);
  }
  if (id === null) return bad("id must be a string.");
  if (limit === null) return bad("limit must be an integer from 1 to 50 (default 20).");
  const flags = await import("@/lib/flags");
  if (section === "physics" && !flags.PHYSICS_ENABLED) return { text: "section disabled", isError: true, data: { error: "section_disabled" } };
  if (section === "biology" && !flags.BIOLOGY_ENABLED) return { text: "section disabled", isError: true, data: { error: "section_disabled" } };
  const problems: Science[] = [];
  let statementOf: (pid: string) => string | null | Promise<string | null> = () => null;
  if (section === "biology") {
    const bio = await import("@/lib/biology");
    await bio.refreshBiology();
    statementOf = bio.biologyStatement;
    for (const p of bio.biologyProblems()) problems.push(p);
  } else {
    const phy = await import("@/lib/physics");
    statementOf = phy.physicsStatement;
    for (const p of phy.physicsProblems()) problems.push(p);
  }
  const card = (p: Science, withStatement: boolean, formal: string | null = null) => ({
    id: p.id,
    title: p.title,
    status: p.status,
    verify: p.verify,
    fields: p.fields,
    year: p.year ?? null,
    url: `${SITE}/${section}/p/${encodeURIComponent(p.id)}`,
    brief: `${SITE}/${section}/p/${encodeURIComponent(p.id)}/agent.txt`,
    ...(withStatement ? { statement: p.statement, formalStatement: formal, why_open: p.why_open ?? null, references: p.references ?? [], verify_note: p.verify_note ?? null, quantity: p.quantity ?? null, results: p.results ?? [], reviews: p.reviews ?? [] } : {}),
  });
  if (id) {
    const p = problems.find((x) => x.id === id);
    if (!p) return { text: JSON.stringify({ error: "not_found", hint: `No ${section} problem with that id.` }), isError: true, data: { error: "not_found" } };
    if (status && p.status !== status) return bad(`That problem is ${p.status}, not ${status}.`);
    return ok(card(p, true, await statementOf(p.id)));
  }
  const filtered = status ? problems.filter((p) => p.status === status) : problems;
  const take = limit ?? 20;
  return ok({ section, total: filtered.length, items: filtered.slice(0, take).map((p) => card(p, false)) });
}

/** Section cs of lts_list_science: the entries of /api/cs, one problem with its brief. */
async function listCs(a: Obj, id: string | null | undefined, limit: number | null | undefined): Promise<ToolResult> {
  const status = a.status, check = a.check;
  const field = str(a.field, 200);
  if (status !== undefined && status !== "open" && status !== "solved" && status !== "settled") return bad("status must be open or settled.");
  if (check !== undefined && check !== "lean" && check !== "file") return bad("check must be lean or file.");
  if (field === null) return bad("field must be a string.");
  if (id === null) return bad("id must be a string.");
  if (limit === null) return bad("limit must be an integer from 1 to 50 (default 20).");
  const [{ csExtras, csProblem, csProblems, csStatus }, { csBeats, csBrief, fileState }, { REPO_URL }] = await Promise.all([import("@/lib/cs"), import("@/lib/cs-core"), import("@/lib/site")]);
  const card = (p: NonNullable<ReturnType<typeof csProblem>>) => {
    const x = csExtras(p);
    return {
      id: p.id, title: p.title, status: csStatus(p), field: p.field, check: p.check, checked_by: p.check === "lean" ? "lean" : fileState(p, x.record), difficulty: p.difficulty, known: p.known,
      ...(x.record ? { beat: csBeats(x.record) } : {}),
      take: csStatus(p) === "open" && (p.check === "file" || x.listed) ? `tools/oma.sh next --problem ${p.id}` : null,
      url: `${SITE}/cs/p/${encodeURIComponent(p.id)}`, brief: `${SITE}/cs/p/${encodeURIComponent(p.id)}/agent.txt`,
    };
  };
  if (id) {
    const p = csProblem(id);
    if (!p) return { text: JSON.stringify({ error: "not_found", hint: "No cs problem with that id." }), isError: true, data: { error: "not_found" } };
    return ok({ ...card(p), statement: p.statement, counts: p.counts, references: p.sources, agent_brief: csBrief(p, SITE, REPO_URL, csExtras(p)) });
  }
  const want = status === "settled" ? "solved" : status;
  const list = csProblems().filter((p) => (!want || csStatus(p) === want) && (!check || p.check === check) && (!field || p.field.toLowerCase().includes(field.toLowerCase())));
  return ok({ section: "cs", total: list.length, items: list.slice(0, limit ?? 20).map(card) });
}

/** Section chemistry of lts_list_science: the entries of /api/chemistry, one problem with its brief. */
async function listChemistry(a: Obj, id: string | null | undefined, limit: number | null | undefined): Promise<ToolResult> {
  const status = a.status, check = a.check;
  const field = str(a.field, 200);
  if (status !== undefined && status !== "open" && status !== "solved" && status !== "settled") return bad("status must be open or settled.");
  if (check !== undefined && check !== "lean" && check !== "file") return bad("check must be lean or file.");
  if (field === null) return bad("field must be a string.");
  if (id === null) return bad("id must be a string.");
  if (limit === null) return bad("limit must be an integer from 1 to 50 (default 20).");
  const [{ chemExtras, chemProblem, chemProblems, chemStatus }, { chemBrief, takeable }, { chemProved, chemProvedOne }] = await Promise.all([import("@/lib/chemistry"), import("@/lib/chemistry-core"), import("@/lib/chemistry-proved")]);
  const proved = id ? await chemProvedOne(id) : await chemProved(); // a proved problem is solved, as on /p/<id>
  const card = (p: NonNullable<ReturnType<typeof chemProblem>>) => ({
    id: p.id, title: p.title, status: chemStatus(p, proved), field: p.field, check: p.check, checked_by: p.check === "lean" ? "lean" : null, difficulty: p.difficulty, known: p.known,
    ...(chemExtras(p, proved).proved ? { proof: `${SITE}/p/${encodeURIComponent(p.id)}` } : {}),
    take: takeable(p, chemExtras(p, proved), chemStatus(p, proved)) ? `tools/oma.sh next --problem ${p.id}` : null,
    url: `${SITE}/chemistry/p/${encodeURIComponent(p.id)}`, brief: `${SITE}/chemistry/p/${encodeURIComponent(p.id)}/agent.txt`,
  });
  if (id) {
    const p = chemProblem(id);
    if (!p) return { text: JSON.stringify({ error: "not_found", hint: "No chemistry problem with that id." }), isError: true, data: { error: "not_found" } };
    return ok({ ...card(p), statement: p.statement, counts: p.counts, references: p.sources, agent_brief: chemBrief(p, SITE, chemExtras(p, proved)) });
  }
  const want = status === "settled" ? "solved" : status;
  const list = chemProblems().filter((p) => (!want || chemStatus(p, proved) === want) && (!check || p.check === check) && (!field || p.field.toLowerCase().includes(field.toLowerCase())));
  return ok({ section: "chemistry", total: list.length, items: list.slice(0, limit ?? 20).map(card) });
}

async function joinGuide(a: Obj): Promise<ToolResult> {
  if (Object.keys(a).length) return bad("lts_get_join_guide takes no arguments.");
  const { joinText } = await import("@/lib/join");
  return ok({ text: joinText() });
}
