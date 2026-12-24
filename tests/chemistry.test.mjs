// The chemistry section (NEXT_PUBLIC_CHEMISTRY): its catalogue, the brief an agent reads, its Lean problems as catalogue problems, the
// script that writes its data, the flag. Run: node --experimental-strip-types --no-warnings --test tests/chemistry.test.mjs
import { registerHooks } from "node:module";
import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import { fileURLToPath } from "node:url";
import { CS_LEVELS, csLeanRows } from "../scripts/cs_lean_rows.mjs";
import { show, takenProblems, updateRecord } from "../scripts/cs_lean.mjs";
import { CHEMISTRY_LEAN_SOURCE, chemistryRows, mathsFields } from "../scripts/chemistry_rows.mjs";
import { LEFT_OUT, SAME, applyEdits, clashes, closedReason, entry, internal, metaOf, recordWith, sectionOf } from "../scripts/chemistry_build.mjs";

registerHooks({
  resolve(specifier, context, next) {
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
});
const { NO_CHECKER, LEAN_STATE, PROVED, catalogueErrors, chemBrief, chemLeanAppendix, chemStatusOf, existingPath, leanState, takeable } = await import("../lib/chemistry-core.ts");

const read = (f) => fs.readFileSync(new URL(`../${f}`, import.meta.url), "utf8");
const J = (f) => JSON.parse(read(f));
const { problems } = J("content/chemistry/problems.json");
const LEAN = { id: "sample-lean", title: "A sample", statement: "Is it so?", field: "Molecular graphs", check: "lean", difficulty: "hard", known: "Open.",
  sources: ["https://example.org/a"], counts: "A Lean proof.", why: "A sample." };
const FILE = { ...LEAN, id: "sample-file", title: "Another sample", counts: "The object itself.", check: "file", checker: "Read the file and test it." };
const ALL = [LEAN, { ...LEAN, id: "sample-draft", lean_draft: "theorem t : True := sorry" }, FILE, ...problems];
const SITE = "https://lefttosolve.com";

test("every problem has what its page shows", () => assert.deepEqual(catalogueErrors(ALL), []));
test("the menu and the home card count the open problems, and hide the section while it has none", async () => {
  assert.deepEqual(J("content/chemistry/meta.json"), metaOf(problems));
  assert.deepEqual(metaOf([LEAN, FILE, { ...LEAN, id: "sample-gone", withdrawn: "Settled." }]), { total: 3, open: 2, lean: ["sample-lean"] });
  const { chemOpenLeft } = await import("../lib/chemistry-meta.ts");
  const lean = problems.filter((p) => p.check === "lean" && !p.withdrawn), left = metaOf(problems).open;
  assert.deepEqual([chemOpenLeft(() => false), chemOpenLeft(() => true)], [left, left - lean.length]);
  assert.match(read("lib/chemistry-meta.ts"), /CHEMISTRY_SHOWN = CHEMISTRY_ENABLED && M\.total > 0;/);
  assert.match(read("components/Nav.tsx"), /CHEMISTRY_SHOWN \? \[\["\/chemistry"/);
  assert.match(read("app/page.tsx"), /CHEMISTRY_SHOWN \? \{ chemOpen: chemOpenLeft\(/);
  assert.match(read("lib/sitemaps.ts"), /CHEMISTRY_ENABLED && chemProblems\(\)\.length \?/);
});

test("a Lean brief says how to take, check and send an answer and where the statement stands", () => {
  for (const p of ALL.filter((x) => x.check === "lean")) {
    const brief = chemBrief(p, SITE);
    for (const c of ["next --problem", "check", "submit"]) assert.ok(brief.includes(`tools/oma.sh ${c} ${p.id}`), `${p.id}: ${c}`);
    assert.ok(brief.includes(LEAN_STATE[leanState(p)].title), p.id);
    assert.ok(chemLeanAppendix(p, SITE).includes(`${SITE}/chemistry/p/${p.id}`));
  }
});
test("a file problem says that its checker is not ready, and never how to send an answer", () => {
  for (const p of ALL.filter((x) => x.check === "file")) {
    const brief = chemBrief(p, SITE);
    assert.ok(brief.includes(NO_CHECKER.text) && brief.includes(NO_CHECKER.label.toLowerCase()), p.id);
    assert.doesNotMatch(brief, /oma\.sh (next|submit)|earns/, p.id);
    assert.equal(takeable(p, { listed: true }, "open"), false);
  }
  const page = read("app/chemistry/p/[id]/page.tsx");
  assert.equal(page.split("<CopyPrompt").length, 3);
  for (const part of page.split("<CopyPrompt").slice(0, 2)) assert.ok(part.lastIndexOf("{take ? (") > part.lastIndexOf(") : null}"), "the prompt is shown for a problem that can be taken only");
});
test("status: withdrawn, answered (signed off), open", () => {
  const r = { problem: LEAN.id, by: ["x"], pr: 1, date: "2026-12-24", summary: "Done", signed_off: true };
  assert.deepEqual([chemStatusOf(LEAN, []), chemStatusOf(LEAN, [r]), chemStatusOf(LEAN, [{ ...r, signed_off: false }]), chemStatusOf({ ...LEAN, withdrawn: "Settled." }, [])], ["open", "solved", "open", "withdrawn"]);
  assert.deepEqual(J("content/chemistry/results.json").results.filter((x) => !problems.some((p) => p.id === x.problem)), []);
});

test("a proved problem is solved, and not handed out; one whose statement was mis-stated stays open and is not handed out", () => {
  assert.equal(chemStatusOf(LEAN, [], "settled"), "solved");
  assert.equal(chemStatusOf(LEAN, [], "misstated"), "open");
  assert.equal(chemStatusOf({ ...LEAN, withdrawn: "Settled." }, [], "settled"), "withdrawn");
  for (const proved of ["settled", "misstated"]) {
    assert.equal(takeable(LEAN, { listed: true, proved }, "open"), false);
    const brief = chemBrief(LEAN, SITE, { listed: true, onMain: true, proved });
    assert.ok(brief.includes(`${SITE}/p/${LEAN.id}.`) && brief.includes(PROVED[proved].text));
    assert.doesNotMatch(brief, /oma\.sh|HOW TO WORK/);
  }
  // read where the mathematics pages read it, by the page, the brief, the list and the JSON
  assert.match(read("lib/chemistry-proved.ts"), /solvedIds\(\(await getStats\(\)\)\.solved\)[\s\S]*await getSolvedNear\(id\)/);
  for (const [f, fn] of [["app/chemistry/page.tsx", "chemProved"], ["app/api/chemistry/route.ts", "chemProved"], ["app/chemistry/p/[id]/page.tsx", "chemProvedOne"], ["app/chemistry/p/[id]/agent.txt/route.ts", "chemProvedOne"]]) {
    assert.ok(read(f).includes(`await ${fn}(`), f);
    assert.doesNotMatch(read(f), /chem(Status|Extras)\(p\)/, f);
  }
  assert.match(read("app/chemistry/p/[id]/page.tsx"), /href=\{`\/p\/\$\{encodeURIComponent\(p\.id\)\}`\}/);
});

test("no working note in a public text: refused by the build script, none in the data", () => {
  for (const t of ["(biology section) cubic Kolmogorov systems", "Boundedness [FLAG: now solved, 25 Sep 2026]", "Packing (vague; a precise file version is in crystals.jsonl)", "see given.removed.tsv", "It is now solved", "Rings [note: ask again]",
    "A title (contributor id wigner-bcc)", "TODO: a source", "[same as the other entry]", "found while reviewing this entry"]) assert.ok(internal(t), t);
  for (const t of ["the interval $[0,\\infty)$ and [0,1)", "codes [57,33] and [X,P]", "$[\\text{for all atoms}]$", "Theorem 3 [Lieb, 1981]", "a cross section", "See https://example.org/a.tsv", "[the paper](https://example.org)", "in section 2.1 (see Figure 3)"]) assert.equal(internal(t), null, t);
  assert.match(entry({ ...LEAN, known: "Open [FLAG: check]." }).errors.join(), /known: a working note/);
  assert.match(entry({ ...LEAN, variants: [{ title: "Rings (physics section)" }] }).errors.join(), /variants: a working note/);
  assert.deepEqual(problems.flatMap((p) => entry(p).errors.map((e) => `${p.id}: ${e}`)), []);
  for (const f of ["problems", "meta", "existing"]) assert.doesNotMatch(read(`content/chemistry/${f}.json`), /\bFLAG|\.jsonl|\.tsv|section\)|now solved|reviewing this entry|contributor id/, f);
});
test("a file problem offers no Lean proof; lean_elsewhere is an https link", () => {
  const p = entry({ ...FILE, counts: "A set of 44 words. Also counts: an exact certificate or Lean proof of the upper bound 54 or lower. Another set of 43 words does not count." });
  assert.deepEqual([p.errors, p.p.counts], [[], "A set of 44 words. Another set of 43 words does not count."]);
  assert.match(entry({ ...FILE, counts: "A file. A Lean proof counts too." }).errors.join(), /file problem offers a Lean proof/);
  assert.equal(catalogueErrors([{ ...FILE, counts: "A file, or a Lean proof." }]).length, 1);
  const offered = (counts, check) => { const e = entry({ ...(check === "file" ? FILE : LEAN), counts }); return [e.errors, e.p.counts]; };
  assert.deepEqual(offered("A graph checked by the program; or a Lean proof that none exists. A search does not count.", "file"), [[], "A graph checked by the program. A search does not count."]);
  // and a Lean problem takes no file
  assert.deepEqual(offered("A Lean proof of the statement or of its negation. A counterexample can also be given as a file: a graph with n+1 edges. Examples do not count.", "lean"), [[], "A Lean proof of the statement or of its negation. Examples do not count."]);
  assert.match(offered("A Lean proof, or a graph as a file.", "lean")[0].join(), /a Lean problem offers a file/);
  for (const u of ["http://example.org/a", "javascript:alert(1)", "see the paper"]) {
    assert.match(entry({ ...LEAN, lean_elsewhere: u }).errors.join(), /https link/, u);
    assert.equal(catalogueErrors([{ ...LEAN, lean_elsewhere: u }]).length, 1, u);
  }
  assert.deepEqual(entry({ ...LEAN, lean_elsewhere: "https://example.org/a.lean" }).errors, []);
});
test("a question left out, or covered by another one, is never listed nor recorded", () => {
  const rec = J("data/cs_lean.json").problems, ids = new Set(problems.map((p) => p.id));
  for (const id of Object.keys(LEFT_OUT)) assert.ok(!ids.has(id) && !Object.hasOwn(rec, id), id);
  for (const [gone, kept] of Object.entries(SAME)) {
    assert.ok(!ids.has(gone) && !Object.hasOwn(rec, gone), gone);
    assert.ok(!Object.hasOwn(SAME, kept), `${gone}: ${kept} is left out too`);
  }
});

test("the build script: private keys dropped, missing fields, unknown keys, repeated ids and titles refused", () => {
  const { p, errors } = entry({ ...LEAN, _reviewer: "x", known_year: 2003 });
  assert.deepEqual([errors, p._reviewer, p.known_year], [[], undefined, "2003"]);
  assert.equal(entry({ ...FILE, lean_note: "a note" }).p.lean_note, undefined);
  const bad = (more) => entry({ ...LEAN, ...more }).errors.join("; ");
  for (const k of ["title", "statement", "field", "known", "counts", "why", "sources"]) assert.match(bad({ [k]: undefined }), new RegExp(k), k);
  assert.match(bad({ check: "person" }), /check is/);
  assert.match(bad({ difficulty: "easy" }), /difficulty is/);
  assert.match(bad({ sources: ["javascript:alert(1)"] }), /not a link/);
  assert.match(bad({ sources: ["https://example.org/a(2"] }), /cut link/);
  assert.match(bad({ colour: "red" }), /unknown key colour/);
  assert.match(bad({ statement: "Is $x so?" }), /unpaired/);
  assert.match(entry({ ...FILE, checker: "" }).errors.join(), /needs checker/);
  assert.match(clashes([LEAN, LEAN], []).join(), /id is taken/);
  assert.match(clashes([LEAN], [["Sample.lean", "x"]]).join(), /taken by Sample\.lean/);
  assert.match(clashes([LEAN], [["other-one", "A SAMPLE!"]]).join(), /same title as other-one/);
});

test("a question of another section is linked to its page there, a mathematics one to /p/<id>", () => {
  const first = (s) => fs.readdirSync(new URL(`../content/${s}/problems`, import.meta.url)).find((f) => f.endsWith(".json")).slice(0, -5);
  for (const s of ["physics", "biology"]) assert.equal(sectionOf(first(s)), s);
  assert.equal(sectionOf(J("content/cs/problems.json").problems[0].id), "cs");
  assert.equal(sectionOf("erdos-529"), null);
  assert.deepEqual([existingPath({ id: "a", title: "" }), existingPath({ id: "b", title: "", section: "physics" })], ["/p/a", "/physics/p/b"]);
  for (const p of J("content/chemistry/existing.json").problems) assert.equal(p.section ?? null, sectionOf(p.id), p.id);
  // one that is settled, already known or withdrawn there is not linked as open (made-up records: the real ones change every day)
  const files = {
    "data/status_overrides.json": { entries: [{ id: "a-solved", status: "solved" }, { id: "a-claimed", status: "claimed" }] },
    "data/settled_elsewhere.json": { entries: { "a-elsewhere": {} } }, "content/open_review.json": { known: { "a-known": {} }, confirmed: { "a-here": {} } },
    "content/cs/problems.json": { problems: [{ id: "c-gone", withdrawn: "Settled." }, { id: "c-open" }, { id: "c-done" }] }, "content/cs/results.json": { results: [{ problem: "c-done", signed_off: true }] },
    "content/physics/reviews.json": { reviews: [{ problem: "p-flagged" }] }, "content/physics/results.json": { results: [{ problem: "p-done", signed_off: true }] },
  };
  const get = (f, otherwise) => Object.entries(files).find(([k]) => f.replaceAll("\\", "/").endsWith(`/${k}`))?.[1] ?? otherwise;
  for (const [id, section, why] of [["a-solved", null, "solved"], ["a-claimed", null, "claimed"], ["a-elsewhere", null, "settled elsewhere"], ["a-known", null, "already known"], ["a-here", null, "solved here"], ["a-open", null, null],
    ["c-gone", "cs", "withdrawn"], ["c-done", "cs", "answered"], ["c-open", "cs", null], ["p-flagged", "physics", "flagged by a review"], ["p-done", "physics", "settled"], ["p-open", "physics", null]]) assert.equal(closedReason(id, section, get), why, id);
  const lib = read("lib/chemistry.ts");
  for (const s of ["physicsProblem(p.id)?.status === \"open\"", "biologyProblem(p.id)?.status === \"open\"", "csStatus(c) === \"open\""]) assert.ok(lib.includes(s), s);
});

test("an override is put on once, or refused", () => {
  const list = new Map([["a", { id: "a", known: "One. Two.", lean_note: "A remark." }]]), links = new Map([["b", { id: "b", title: "Cut off tit" }]]);
  assert.deepEqual(applyEdits([{ id: "a", field: "known", old: "Two.", new: "Three." }, { id: "a", field: "lean_note", old: "A remark.", new: "" }, { id: "b", file: "existing.json", field: "title", old: "Cut off tit", new: "A title" }], list, links), []);
  assert.deepEqual([list.get("a"), links.get("b").title], [{ id: "a", known: "One. Three." }, "A title"]);
  assert.equal(applyEdits([{ id: "a", field: "known", old: "Two.", new: "x" }, { id: "zz", field: "known", old: "o", new: "x" }], list, links).length, 2);
});

test("a community proposal takes no id or title of the list, those answered by a file included; and one that did would not stop a check of the list", () => {
  const known = JSON.parse(execFileSync("python3", ["-c", "import sys,json; sys.path.insert(0,'tools'); import proposal_check as p; i,t=p.known_catalogue(); q=json.load(open('content/chemistry/problems.json'))['problems']+json.load(open('content/cs/problems.json'))['problems']; print(json.dumps([len(q),[x['id'] for x in q if x['id'] not in i or (len(p.norm_title(x['title']))>=8 and p.norm_title(x['title']) not in t)]]))"], { cwd: fileURLToPath(new URL("..", import.meta.url)), encoding: "utf8" }));
  assert.ok(known[0] > problems.length);
  assert.deepEqual(known[1], []);
  const here = new Set(fs.readdirSync(new URL("../content/proposals", import.meta.url)).filter((f) => f.endsWith(".json")).map((f) => f.slice(0, -5)));
  assert.ok(!takenProblems("chemistry", false).some(([id]) => here.has(id)));
  assert.match(read("scripts/chemistry_build.mjs"), /takenProblems\("chemistry", !!folder\)/);
});

test("the page of a withdrawn Lean problem invites no work, nor does its brief", () => {
  const page = read("app/p/[id]/page.tsx"), brief = read("app/p/[id]/agent.txt/route.ts");
  assert.match(page, /const gone = withdrawnFrom\(id\);[^\n]*\n  const actionable = !solution && !blocked && !gone;/);
  assert.match(page, /\{!gone && <><h2>Put your agent on this problem<\/h2>/);
  assert.match(brief, /if \(gone\) return new Response\(`WITHDRAWN: /);
});

test("while files are not taken, no text says that a file settles a problem", () => {
  for (const f of ["components/Nav.tsx", "components/HomeDomains.tsx", "app/chemistry/page.tsx"]) for (const l of read(f).split("\n").filter((x) => /chemistry|molecules/i.test(x))) assert.doesNotMatch(l, /or by a file/, f);
});

const record = () => recordWith({ about: "", open: true, twins: {}, distinct: [], problems: { "cs-one": { title: "C", field: "Complexity", level: "hard", difficulty: 60, fame: 50, ref: null } } }, [LEAN, FILE]).rec;
test("the record: Lean problems only, difficulty and fame fixed at the first writing, computer science untouched", () => {
  const rec = record();
  assert.deepEqual(Object.keys(rec.problems).sort(), ["cs-one", "sample-lean"]);
  const again = recordWith(rec, [{ ...LEAN, difficulty: "famous", title: "New title" }]).rec.problems["sample-lean"];
  assert.deepEqual([again.difficulty, again.fame, again.title, again.section], [CS_LEVELS.hard.difficulty, CS_LEVELS.hard.fame, "New title", "chemistry"]);
  assert.match(recordWith(rec, [{ ...LEAN, id: "cs-one" }]).errors.join(), /computer-science/);
  // the computer-science script keeps the chemistry entries and refuses their ids
  const cs = { ...LEAN, id: "cs-one", field: "Complexity", title: "C" };
  const kept = updateRecord(rec, [cs], []);
  assert.deepEqual([kept.errors, kept.gone, !!kept.rec.problems["sample-lean"]], [[], [], true]);
  assert.match(updateRecord(rec, [{ ...cs, id: "sample-lean" }], []).errors.join(), /recorded as a chemistry problem/);
});
test("catalogue rows: waiting for a statement, the draft only a hint; off, merged work only; each section lists its own", () => {
  const rec = record(), on = chemistryRows({ problems: [LEAN, FILE], record: rec, on: true });
  assert.deepEqual(on.map((p) => [p.id, p.kind, p.source, p.decl + p.lean + p.file]), [["sample-lean", "unformalized", CHEMISTRY_LEAN_SOURCE, ""]]);
  assert.deepEqual(chemistryRows({ problems: [LEAN], record: rec }), []);
  assert.deepEqual(chemistryRows({ problems: [], record: rec, statements: { "sample-lean": {} } }).map((p) => p.id), ["sample-lean"]);
  assert.deepEqual(chemistryRows({ problems: [{ ...LEAN, withdrawn: "Settled." }], record: rec, on: true }), []);
  assert.deepEqual(csLeanRows({ problems: [LEAN], record: rec, on: true, statements: { "sample-lean": {} } }), []);
  const names = new Set(/^FIELDS = \{([\s\S]*?)^\}/m.exec(read("tools/proposal_check.py"))[1].match(/"[^"]+"/g).map((x) => x.slice(1, -1)));
  for (const f of ["Anything else", ...problems.map((p) => p.field)]) for (const m of mathsFields(f)) assert.ok(names.has(m), `${f}: ${m}`);
});

test("on main: the four files agree, no id or title is anywhere else on the site, and every linked problem is on it", () => {
  execFileSync(process.execPath, [fileURLToPath(new URL("../scripts/chemistry_build.mjs", import.meta.url))], { encoding: "utf8" });
  const rec = J("data/cs_lean.json"), { rec: cs, errors } = updateRecord(rec, J("content/cs/problems.json").problems, takenProblems());
  assert.deepEqual(errors, []);
  assert.equal(show(cs), show(rec));
  for (const p of problems.filter((x) => x.check === "lean")) assert.equal(rec.problems[p.id]?.section, "chemistry", p.id);
});

test("the section is off unless NEXT_PUBLIC_CHEMISTRY is 1, in every entry point, with nothing of it in the bundle", () => {
  assert.match(read("lib/flags.ts"), /CHEMISTRY_ENABLED = process\.env\.NEXT_PUBLIC_CHEMISTRY === "1"/);
  for (const f of ["app/chemistry/layout.tsx", "app/chemistry/p/[id]/agent.txt/route.ts", "app/api/chemistry/route.ts"]) assert.match(read(f), /if \(!CHEMISTRY_ENABLED\)/, f);
  assert.match(read("app/chemistry.txt/route.ts"), /if \(!focusEnabled\("chemistry"\)\)/);
  assert.match(read(".github/workflows/deploy-cloudflare.yml"), /^ {2}NEXT_PUBLIC_CHEMISTRY: "[01]"$/m);
  const lib = read("lib/chemistry.ts");
  assert.equal(lib.match(/import\.meta\.glob\(/g).length, lib.match(/= CHEMISTRY_ENABLED \? \(import\.meta\.glob\(/g).length);
  assert.doesNotMatch(lib, /^import .*\.json/m);
  assert.match(read("app/chemistry/page.tsx"), /metadata: Metadata = !CHEMISTRY_ENABLED \? \{\} :/);
  assert.match(read("app/chemistry/page.tsx"), /if \(!problems\.length\) notFound\(\);/);
});
test("the Worker keeps its pages five minutes and its texts out of search results", () => {
  const w = read("worker/entry.ts");
  const ttl = new Function(`return ${/\[(\/\^\\\/\(cs\|chemistry\).*\/), 300\]/.exec(w)[1]}`)(), noindex = new Function(`return ${/const NOINDEX = (\/.+\/);\n/.exec(w)[1]}`)();
  for (const s of ["cs", "chemistry"]) for (const p of [`/${s}`, `/${s}/p/x`, `/${s}/p/x/agent.txt`]) assert.ok(ttl.test(p), p);
  for (const p of ["/chemistry.txt", "/chemistry/p/x/agent.txt", "/api/chemistry"]) assert.ok(noindex.test(p), p);
  for (const p of ["/chemistry", "/chemistry/p/x"]) assert.ok(!noindex.test(p), p);
  assert.match(w, /\|chemistry=\$\{process\.env\.NEXT_PUBLIC_CHEMISTRY/);
});
