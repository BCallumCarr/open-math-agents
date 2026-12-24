// The desk (app/api/desk/next) with the computer-science section on and a small list, for tests/desk-cs.test.mjs,
// tests/desk-chemistry.test.mjs (CHEMISTRY_ON=1) and tests/test_oma_cs.sh: the route, lib/cs.ts and lib/cs-core.ts are the real ones; the database, the mathematics
// catalogue and the team modules are stubs. import { GET, state } from "./cs_desk_stub.mjs".
import { registerHooks } from "node:module";

const P = (id, check, field, more = {}) => ({ id, title: `EXAMPLE ONLY: ${id}`, statement: `EXAMPLE ONLY: the statement of ${id}.`, field, check, difficulty: "hard",
  known: "Open.", sources: ["https://example.org/"], counts: "EXAMPLE.", why: "EXAMPLE.", ...(check === "file" ? { checker: "Read the file." } : {}), ...more });
export const PROBLEMS = [
  P("example-code", "file", "Coding theory"), P("example-person", "file", "Algorithms"),
  P("example-gone", "file", "Coding theory", { withdrawn: "It was settled in 2020." }), P("example-done", "file", "Coding theory"),
  P("example-lean", "lean", "Complexity", { lean_draft: "theorem t : True := sorry" }), P("example-lean-ready", "lean", "Complexity"), P("example-lean-unlisted", "lean", "Complexity"),
  P("example-lean-gone", "lean", "Complexity", { withdrawn: "It was settled in 2022." }), P("example-lean-gone-ready", "lean", "Complexity", { withdrawn: "It was settled in 2023." }),
];
export const CHEMISTRY = [
  P("example-chem-lean", "lean", "Molecular graphs", { lean_draft: "theorem t : True := sorry" }), P("example-chem-ready", "lean", "Crystals"), P("example-chem-unlisted", "lean", "Crystals"),
  P("example-chem-file", "file", "Crystals"), P("example-chem-gone", "lean", "Crystals", { withdrawn: "It was settled in 2021." }), P("example-chem-gone-ready", "lean", "Crystals", { withdrawn: "It was settled in 2024." }),
];
const CODE = { program: "words", test: "hamming", q: 2, measure: "words", direction: "above", cells: [{ n: 3, d: 2, beat: 3 }], record: 3, max_words: 100, limits: { cpu_seconds: 60, max_bytes: 1048576, memory_mb: 512 }, not_checked: "Nothing else is claimed." };
export const RECORDS = { "example-code": { id: "example-code", ...CODE }, "example-done": { id: "example-done", ...CODE } };
export const state = globalThis.__csDesk = { crowd: {}, solved: [], onMain: [], elsewhere: {}, held: {}, taken: [],
  glob: { "/content/chemistry/problems.json": { "/content/chemistry/problems.json": { problems: CHEMISTRY } },
    "/content/cs/problems.json": { "/content/cs/problems.json": { problems: PROBLEMS } },
    "/data/cs_lean.json": { "/data/cs_lean.json": { twins: {} } },
    "/content/cs/checkers.json": { "/content/cs/checkers.json": { checkers: RECORDS } },
    "/tools/cs/records/*.json,/tools/cs/more/records/*.json": Object.fromEntries(Object.entries(RECORDS).map(([id, r]) => [`/tools/cs/records/${id}.json`, r])),
    "/content/cs/results.json": { "/content/cs/results.json": { results: [
      { problem: "example-done", by: ["someone"], pr: 7, date: "2026-12-01", summary: "4 words", value: 4, outcome: "improved", cell: { length: 3, min_distance: 2 }, signed_off: true, reviewer: "r" },
      { problem: "example-code", by: ["someone"], pr: 8, date: "2026-12-01", summary: "not signed", value: 9, outcome: "improved" }] } } } };
globalThis.__csGlob = (pattern) => state.glob[pattern] ?? {};

const STUBS = {
  "server-only": "",
  "@/lib/physics": `export const physicsProblems = () => [], physicsProblem = () => null, physicsStatement = () => null;`,
  "@/lib/biology": `export const biologyProblems = () => [], biologyProblem = () => null, biologyStatement = () => null;`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => true;`,
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f();`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = process.env.CS_OFF !== "1", CHEMISTRY_ENABLED = process.env.CHEMISTRY_ON === "1";`,
  "@/lib/catalog": `
    const P = (id, kind) => ({ id, decl: id, title: id, kind, source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P("Fine.fine_1", "open"), P("example-lean", "unformalized"), P("example-lean-ready", "open"), ...(process.env.CS_OFF === "1" ? [] : [P("example-lean-gone", "unformalized"), P("example-lean-gone-ready", "open")]),
      ...(process.env.CHEMISTRY_ON === "1" ? [P("example-chem-lean", "unformalized"), P("example-chem-ready", "open"), P("example-chem-gone", "unformalized"), P("example-chem-gone-ready", "open")] : [])];
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => getProblem(id) && ({ ...getProblem(id), statement: "EXAMPLE", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "-- proof skeleton\\n", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "-- statement skeleton\\ntheorem main : True := by\\n  sorry\\n";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const S = globalThis.__csDesk;
    export const leaseInfo = async () => null, reportElsewhere = async () => true, addNote = async () => ({ ok: true }), touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true, deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => S.elsewhere, getLiveMap = async () => new Map(Object.entries(S.crowd));
    // lib/norepeat.ts: what the handle released lately and the stale problems (null: none, the choice as before)
    export const getNoRepeat = async (handle) => { const n = S.norepeat; S.norepeatAsked = [...(S.norepeatAsked ?? []), handle];
      return n ? { released: new Set(n.released ?? []), stale: new Set(n.stale ?? []) } : null; };
    export const getStats = async () => { if (S.down) throw new Error("down"); return { solved: S.solved.map((problem_id) => ({ problem_id })) }; }, getSolvedNear = async () => (await getStats()).solved, getSteps = async () => [], getStepRows = async () => S.steps ?? [];`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), boardOp = async () => null, BoardOff = class extends Error {}, deadEnds = async () => [],
    claimTeam = async (id) => { const S = globalThis.__csDesk; S.taken.push(id); return S.held[id] ? { held: true, lease: "x", ...S.held[id] } : { lease: "22222222-2222-2222-2222-222222222222", boardOn: false }; };`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h,
    isBioLease = () => false, UUID = /^[0-9a-f-]{36}$/, bodyText = (r) => r.text(), postRequired = () => {}, postOptions = () => {};`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, csPoints = () => 65, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = process.env.CS_STUB_SITE || "https://example.invalid", REPO = "lefttosolve2/open-math-agents";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id });`,
  "@/lib/deskoffline": `export const OFFLINE_LEASE = /^offline-/, notStored = () => ({}), countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  "@/lib/submissions": `export const getPrList = async () => ({ at: new Date().toISOString(), prs: [], queue: {} });`,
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
    const r = next(url, context);
    // Vite's import.meta.glob, read from the small list above
    return /\/lib\/(cs|chemistry)\.ts$/.test(url) ? { ...r, source: String(r.source).replaceAll("import.meta.glob(", "globalThis.__csGlob(") } : r;
  },
});
export const { GET } = await import("../app/api/desk/next/route.ts");
