#!/usr/bin/env node
// Writes the chemistry section's data from the reviewed texts, and checks it.
//   node scripts/chemistry_build.mjs                       check only: exit 1 and say what is wrong
//   node scripts/chemistry_build.mjs --from <folder>       take in every <folder>/*.ok.jsonl (one problem per line, keys that start
//                                                       with _ dropped) and *.existing.tsv (first column: the id of a question
//                                                       the site already has; its title is the site's own), then check and write
//   ... --fresh                                         start from nothing instead of adding to the lists that are there
// It writes content/chemistry/problems.json, meta.json (the counts of the menu and the home card) and existing.json, and adds the Lean problems to
// data/cs_lean.json, the permanent record that tools/lint.py reads ("section": "chemistry"): an id is never taken out of it and
// its difficulty and fame never change. A problem already on the list is replaced by the new text of the same id. To take
// one off the list, give it a "withdrawn" reason. Nothing is written when anything is wrong.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { CS_ID, CS_LEVELS } from "./cs_lean_rows.mjs";
import { plain, san, show, takenProblems } from "./cs_lean.mjs";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const DIR = path.join(ROOT, "content", "chemistry"), RECORD = path.join(ROOT, "data", "cs_lean.json");
const J = (f, otherwise) => (fs.existsSync(f) ? JSON.parse(fs.readFileSync(f, "utf8")) : otherwise);
const kept = new Map();
/** The same for a file read for every question: kept in memory. */
const K = (f, otherwise) => { if (!kept.has(f)) kept.set(f, J(f, otherwise)); return kept.get(f); };

/** The keys of an entry, in the order they are written: those of content/cs/problems.json. */
export const KEYS = ["id", "title", "statement", "field", "check", "difficulty", "known", "sources", "listed", "counts", "why", "known_by", "known_year", "pick",
  "checker", "checker_lean", "lean_draft", "lean_elsewhere", "lean_note", "variants", "withdrawn"];
const TEXTS = ["title", "statement", "field", "known", "counts", "why"];

/** Problems never listed because another one of the list (or of the site) asks the same, or settles it: a proof of the kept one would be paid
 * twice. Lean ids are permanent (data/cs_lean.json), so a pair is written here before anything is recorded; an id here is
 * skipped every time the lists are taken in. */
export const SAME = {
  "molecular-global-rigidity-conjecture": "molecular-graph-global-rigidity-conjecture", // the same conjecture, stated with a count of edges between parts
  "heisenberg-odd-ring-k-rule": "heisenberg-spin-rings-odd-k-rule", // the same rule from the same paper
  "heisenberg-odd-ring-ground-state-spin": "heisenberg-spin-rings-odd-k-rule", // the rule in the two lowest sectors gives it
  "knot-entropy-prime-factor-exponent": "knotted-polygon-growth-rate-equals-unknot", // it implies the growth rate
  "atom-binding-n-electrons-binds-n-minus-one": "atomic-ionization-energies-convexity", // the convexity implies it
  "chem-chaos-one-nonlinear-monomial": "chem-chaos-no-positive-nonlinear-term", // its only nonlinear term, -xy, is negative: a special case
  "buffered-m-curves-every-degree": "chemical-m-curves-every-even-degree", // a buffered curve is a chemical one: it implies the kept one
  "algebraic-limit-cycles-chemical-even-degree": "chemical-m-curves-every-even-degree", // x' = h - x h_y, y' = x h_x turns the ovals into limit cycles
  "robust-chemical-predicates-are-thresholds": "robust-chemical-functions-floor-affine", // the voters can switch an output between 0 and 1
  "endotactic-transient-order-three": "crnt-endotactic-explosion-order-three", // on the site: a network that explodes is transient
  "lennard-jones-eight-atoms-global-minimum": "lennard-jones-eight-atom-cluster-minimum", // on the site (physics): the same cluster and energy
  "cubic-lattice-dimer-entropy-better-bounds": "cubic-lattice-dimer-constant", // on the site (physics): the same constant, with a sharper bound already
};

/** Problems left out for another reason: never listed while they stand here. */
export const LEFT_OUT = {
  "infinite-steady-states-fewer-vertices": "its target rests on an example that is not published",
  "infinite-steady-states-deficiency-two": "its target rests on an example that is not published",
  "endotactic-no-stationary-order-three": "its target rests on an example that is not published",
  "neutral-atom-density-decreases-from-nucleus": "its source could not be read",
};

/** The first trace of a working note in a public text, or null. Brackets of mathematics ([0,1), [X,P], [57,33]) are not notes. */
export function internal(text) {
  const plainText = String(text).replace(/https?:\/\/\S+/g, " ");
  const prose = plainText.replace(/\$\$[\s\S]*?\$\$|(?<!\\)\$[^$]*\$/g, " ");
  for (const [t, re] of [
    [plainText, /\bFLAG(?:GED)?\b|\bTODO\b|\bFIXME\b|\bTBD\b|\bXXX\b/],
    [plainText, /[\w-]*\.(?:jsonl|tsv)\b/i],
    [plainText, /\((?:[a-z -]+ )?section\)/i],
    [plainText, /\b(?:now solved|contributor id|coordinator|sub-?agents?|proposer|reviewer|(?:reviewing|when we read) this entry|our (?:catalogue|list|notes?|review|search(?:es)?|reading)|other agents?|precise file version)\b/i],
    [prose, /\((?:vague|dup(?:licate)?|check|note|unsure|to check|same as|see also)\b[^)]*\)/i],
    [prose, /\[\s*(?:note|flag|check|see|our|now|sic|nb|dup|review|internal|status|unsure|to)\b[^\]]*\](?!\()/i],
    [prose, /\[[^\]]*[a-z]{3,}[ ,:;]+[^\]]*[a-z]{3,}[^\]]*\](?!\()/i],
  ]) { const m = re.exec(t); if (m) return m[0].slice(0, 80); }
  return null;
}
/** Every public text of an entry as [key, text], links left out. Lean code uses square brackets of its own: only its words are read. */
const texts = (p) => Object.entries(p).flatMap(([k, v]) => k === "sources" || k === "lean_elsewhere" ? []
  : k === "variants" && Array.isArray(v) ? v.flatMap((x) => Object.values(x ?? {}).filter((t) => typeof t === "string").map((t) => [k, t]))
  : typeof v !== "string" ? [] : [[k, k === "lean_draft" || k === "lean_note" || (k === "checker" && p.checker_lean) ? v.replace(/[[\]]/g, " ") : v]]);

/** One entry without its private keys, and what is wrong with it. */
export function entry(raw) {
  const errors = [], p = {};
  if (!raw || typeof raw !== "object" || Array.isArray(raw)) return { p, errors: ["not an object"] };
  for (const k of Object.keys(raw)) if (!k.startsWith("_") && !KEYS.includes(k)) errors.push(`unknown key ${k}`);
  for (const k of KEYS) if (raw[k] !== undefined && raw[k] !== null && raw[k] !== "") p[k] = raw[k];
  // a working note or a draft for Lean has no place on a problem answered by a file (lib/chemistry-core.ts catalogueErrors)
  // (and its page says that no answer can be accepted yet: no offer of a Lean proof next to the file)
  if (p.check === "file") {
    delete p.lean_draft; delete p.lean_note;
    if (typeof p.counts === "string") p.counts = p.counts.replace(/\s*\bAlso counts:[^.]*\bLean proof\b[^.]*\.(?=\s|$)/g, "").replace(/[;,] or a Lean proof\b[^.;]*(?=\.(?:\s|$))/g, "")
      .replace("(Lean or certified finite search)", "(a certified finite search)").replace("; a proof of it counts too.", ".").replace(" and is accepted as a partial result.", ".").trim();
    if (/\bLean\b/.test(p.counts ?? "")) errors.push("counts: a file problem offers a Lean proof");
  }
  // (and a Lean problem is settled by Lean alone: a file is not taken)
  if (p.check === "lean" && typeof p.counts === "string") {
    p.counts = p.counts.split(/(?<=\.)\s+/).filter((s) => !/\bcan (?:also )?be given as a file\b/.test(s)).join(" ");
    if (/\bas a file\b/.test(p.counts)) errors.push("counts: a Lean problem offers a file");
  }
  if (typeof p.counts === "string") p.counts = p.counts.replace(" The other size measures are separate problems.", "");   // (they are left out: LEFT_OUT)
  if (typeof p.variants === "string") p.variants = [{ title: p.variants }];
  // (where an example comes from is no part of what is known)
  if (typeof p.known === "string") p.known = p.known.replace(/, found while reviewing this entry on \d+ \w+ \d{4}(?: and(?= )|,)?(?= )/g, (m) => (/and$/.test(m) ? "," : ""));
  if (typeof p.known_year === "number") p.known_year = String(p.known_year);
  if (typeof p.id !== "string" || !CS_ID.test(p.id)) errors.push("an id is 5 to 71 small letters, digits and dashes");
  for (const k of TEXTS) if (typeof p[k] !== "string" || !p[k].trim()) errors.push(`${k} is missing`);
  for (const k of ["listed", "known_by", "known_year", "checker", "lean_draft", "lean_elsewhere", "lean_note", "withdrawn"]) if (p[k] !== undefined && typeof p[k] !== "string") errors.push(`${k} is not a text`);
  if (!["lean", "file"].includes(p.check)) errors.push(`check is ${JSON.stringify(p.check)}, not lean or file`);
  if (!Object.hasOwn(CS_LEVELS, p.difficulty ?? "")) errors.push(`difficulty is ${JSON.stringify(p.difficulty)}, not ${Object.keys(CS_LEVELS).join(", ")}`);
  if (!Array.isArray(p.sources) || !p.sources.length) errors.push("sources are missing");
  else for (const u of p.sources) {
    if (typeof u !== "string" || !/^https?:\/\/[^\s<>"']+$/.test(u)) errors.push(`a source is not a link: ${String(u).slice(0, 80)}`);
    else if ((u.match(/\(/g) ?? []).length !== (u.match(/\)/g) ?? []).length || /[.,;:]$/.test(u)) errors.push(`a cut link: ${u}`);
  }
  if (p.lean_elsewhere !== undefined && !/^https:\/\/[^\s<>"']+$/.test(p.lean_elsewhere)) errors.push("lean_elsewhere is not an https link");
  for (const [k, t] of texts(p)) { const m = internal(t); if (m) errors.push(`${k}: a working note: ${m}`); }
  if (p.check === "file" && !p.checker) errors.push("a file problem needs checker: what the program will test");
  if (p.variants !== undefined && !(Array.isArray(p.variants) && p.variants.every((v) => v && typeof v.title === "string"))) errors.push("variants are not a list of {title, known}");
  for (const k of [...TEXTS, "known_by", "checker"]) if (typeof p[k] === "string" && (p[k].match(/(?<!\\)\$/g) ?? []).length % 2) errors.push(`${k}: unpaired $`);
  return { p, errors };
}

/** What is wrong with a list next to what the site already has: `taken` is [[id, title]], ids under the san() rule of tools/lint.py. */
export function clashes(list, taken) {
  const errors = [], ids = new Map(taken.map(([id]) => [san(id), id])), titles = new Map(taken.map(([id, t]) => [plain(t), id]));
  for (const p of list) {
    const s = san(p.id), t = plain(p.title);
    if (ids.has(s)) errors.push(`${p.id}: the id is taken by ${ids.get(s)}`);
    else if (titles.has(t)) errors.push(`${p.id}: same title as ${titles.get(t)}`);
    ids.set(s, p.id); titles.set(t, p.id);
  }
  return errors;
}

/** The section of the site that has a problem, null for the mathematics catalogue (whose pages are /p/<id>). */
export function sectionOf(id) {
  for (const s of ["physics", "biology"]) if (fs.existsSync(path.join(ROOT, "content", s, "problems", `${id}.json`))) return s;
  return K(path.join(ROOT, "content", "cs", "problems.json"), { problems: [] }).problems.some((p) => p.id === id) ? "cs" : null;
}

/** Why a question of another catalogue is not linked as open: settled, flagged, claimed, withdrawn or taken off there; null when it is open.
 * (The page looks again: lib/chemistry.ts openThere, and the accepted proofs.) */
export function closedReason(id, section = sectionOf(id), get = K) {
  if (section === "physics" || section === "biology") {
    const of = (f) => get(path.join(ROOT, "content", section, `${f}.json`), {})[f] ?? [];
    return of("reviews").some((r) => r.problem === id) ? "flagged by a review" : of("results").some((r) => r.problem === id && r.signed_off) ? "settled" : null;
  }
  if (section === "cs") {
    const p = get(path.join(ROOT, "content", "cs", "problems.json"), { problems: [] }).problems.find((x) => x.id === id);
    return p?.withdrawn ? "withdrawn" : get(path.join(ROOT, "content", "cs", "results.json"), { results: [] }).results.some((r) => r.problem === id && r.signed_off) ? "answered" : null;
  }
  const status = get(path.join(ROOT, "data", "status_overrides.json"), { entries: [] }).entries.find((e) => e.id === id)?.status;
  if (status === "solved" || status === "claimed") return status;
  if (Object.hasOwn(get(path.join(ROOT, "data", "settled_elsewhere.json"), { entries: {} }).entries, id)) return "settled elsewhere";
  const review = get(path.join(ROOT, "content", "open_review.json"), {});
  return Object.hasOwn(review.known ?? {}, id) ? "already known" : Object.hasOwn(review.confirmed ?? {}, id) ? "solved here" : null;
}

/** The record with the chemistry Lean problems of the list added or their titles refreshed; the other entries are untouched. */
export function recordWith(old, list) {
  const errors = [], rec = { ...old, twins: old.twins ?? {}, distinct: old.distinct ?? [], problems: { ...old.problems } };
  for (const p of list.filter((x) => x.check === "lean")) {
    const had = rec.problems[p.id], level = CS_LEVELS[p.difficulty];
    if (Object.hasOwn(rec.twins, p.id) || (had && had.section !== "chemistry")) { errors.push(`${p.id}: recorded as a computer-science problem`); continue; }
    rec.problems[p.id] = { title: p.title, field: p.field, level: had?.level ?? p.difficulty, difficulty: had?.difficulty ?? level.difficulty, fame: had?.fame ?? level.fame, ref: p.sources[0], section: "chemistry" };
  }
  return { rec, errors };
}

/** The numbers read without the list (lib/chemistry-meta.ts). */
/** The edits of an overrides file ([{id, field, old, new, file?: "existing.json"}]) put on the entries: each old text must stand there exactly once. */
export function applyEdits(edits, problems, existing) {
  const errors = [];
  for (const e of edits) {
    const p = (e.file === "existing.json" ? existing : problems).get(e.id), had = p?.[e.field];
    if (typeof had !== "string" || !e.old || had.split(e.old).length !== 2) { errors.push(`override ${e.id} ${e.field}: its old text is not there once`); continue; }
    const now = had.split(e.old).join(e.new).trim();
    if (now) p[e.field] = now; else delete p[e.field];
  }
  return errors;
}

export const metaOf = (list) => { const open = list.filter((p) => !p.withdrawn); return { total: list.length, open: open.length, lean: open.filter((p) => p.check === "lean").map((p) => p.id) }; };
const lines = (rows) => rows.map((r) => JSON.stringify(r)).join(",\n");
export const showProblems = (updated, list) => `{\n"updated":${JSON.stringify(updated)},\n"problems":[\n${list.map((p) => JSON.stringify(p, null, 0).replace(/^\{/, "{\n").replace(/\}$/, "\n}")).join(",\n")}\n]\n}\n`;

function read(folder) {
  const errors = [], problems = [], existing = new Map(), from = new Map();
  const files = fs.readdirSync(folder).sort();
  for (const f of files.filter((x) => x.endsWith(".ok.jsonl"))) {
    fs.readFileSync(path.join(folder, f), "utf8").split("\n").forEach((l, i) => {
      if (!l.trim()) return;
      const at = `${f}:${i + 1}`;
      let raw;
      try { raw = JSON.parse(l); } catch { errors.push(`${at}: not JSON`); return; }
      if (Object.hasOwn(SAME, raw?.id ?? "")) { console.log(`${at}: ${raw.id} is left out, ${SAME[raw.id]} covers it`); return; }
      if (Object.hasOwn(LEFT_OUT, raw?.id ?? "")) { console.log(`${at}: ${raw.id} is left out, ${LEFT_OUT[raw.id]}`); return; }
      const { p, errors: e } = entry(raw);
      errors.push(...e.map((m) => `${at} ${p.id ?? "?"}: ${m}`));
      if (typeof p.id !== "string") return;
      if (from.has(p.id)) errors.push(`${at} ${p.id}: also in ${from.get(p.id)}`);
      else { from.set(p.id, at); problems.push(p); }
    });
  }
  for (const f of files.filter((x) => x.endsWith(".existing.tsv"))) {
    fs.readFileSync(path.join(folder, f), "utf8").split("\n").forEach((l, i) => {
      const [id, ...notes] = l.split("\t").map((x) => x.trim());
      if (!id || (i === 0 && id.toLowerCase() === "id")) return;
      existing.set(id, `${existing.get(id) ?? ""} ${notes.join(" ")}`); // (two lists may both have it; the notes are never published)
    });
  }
  // one that a reader removed appears nowhere: neither on a list nor as a link
  for (const f of files.filter((x) => x.endsWith(".removed.tsv"))) for (const l of fs.readFileSync(path.join(folder, f), "utf8").split("\n")) {
    const id = l.split("\t")[0].trim().split(" / ").pop();
    if (id && (from.has(id) || existing.has(id))) errors.push(`${f}: ${id} was removed`);
  }
  console.log(`${files.filter((x) => x.endsWith(".ok.jsonl")).length} problem files, ${files.filter((x) => x.endsWith(".existing.tsv")).length} lists of existing ones`);
  return { errors, problems, existing };
}

function main(args) {
  const at = args.indexOf("--from"), folder = at >= 0 ? args[at + 1] : null;
  if (at >= 0 && !(folder && fs.existsSync(folder))) { console.error("--from needs a folder"); return 2; }
  const files = { problems: path.join(DIR, "problems.json"), meta: path.join(DIR, "meta.json"), existing: path.join(DIR, "existing.json") };
  const was = { list: J(files.problems, { problems: [] }), existing: J(files.existing, { problems: [] }).problems };
  const fresh = args.includes("--fresh");
  const errors = [], byId = new Map((fresh ? [] : was.list.problems).map((p) => [p.id, p])), links = new Map((fresh ? [] : was.existing).map((p) => [p.id, p]));
  // (large: read once. A community proposal cannot take an id or a title of the list, tools/proposal_check.py; should one get in
  // all the same, a check of the list alone (CI) does not stop on it, only taking a list in does)
  const site = takenProblems("chemistry", !!folder);
  const edits = args.includes("--overrides") ? JSON.parse(fs.readFileSync(args[args.indexOf("--overrides") + 1], "utf8")) : [];
  if (folder) {
    const got = read(folder);
    errors.push(...got.errors);
    for (const p of got.problems) byId.set(p.id, p);
    // a question of another catalogue: its title there, and only while it is open there
    const names = new Map(site);
    for (const kept of Object.values(SAME)) if (names.has(kept) && !got.existing.has(kept)) got.existing.set(kept, "");   // (it stands for one left out)
    for (const [id, notes] of got.existing) {
      const section = sectionOf(id), closed = closedReason(id, section) ?? (/\bnow (?:solved|settled)\b|\bclaimed solved\b/i.test(notes) ? "reported solved" : null);
      if (!names.has(id)) errors.push(`existing ${id}: no problem of the site has this id`);
      else if (closed) { links.delete(id); console.log(`existing ${id}: not linked, ${closed}`); }
      else links.set(id, { id, title: names.get(id), section: section ?? undefined });
    }
    for (const [gone, kept] of Object.entries(SAME)) { byId.delete(gone); if (fresh && !byId.has(kept) && !names.has(kept)) errors.push(`${kept} is not on the site, and ${gone} is left out for it`); }
  }
  errors.push(...applyEdits(edits, byId, links));
  const list = [...byId.values()].sort((a, b) => (a.id < b.id ? -1 : 1));
  const existing = [...links.values()].sort((a, b) => a.title.localeCompare(b.title, "en"));
  for (const p of list) errors.push(...entry(p).errors.map((m) => `${p.id}: ${m}`));
  errors.push(...clashes(list, site));
  for (const p of existing) { const m = internal(p.title); if (m) errors.push(`existing ${p.id}: a working note: ${m}`); }
  const old = J(RECORD, null);
  if (!old) { console.error("data/cs_lean.json is missing"); return 1; }
  const { rec, errors: wrong } = recordWith(old, list);
  for (const id of Object.keys(LEFT_OUT)) if (byId.has(id) || Object.hasOwn(old.problems, id)) errors.push(`${id}: ${LEFT_OUT[id]}`);
  for (const id of Object.keys(SAME)) if (byId.has(id) || Object.hasOwn(old.problems, id)) errors.push(`${id}: ${SAME[id]} covers it`);
  const lost = Object.keys(old.problems).filter((id) => old.problems[id].section === "chemistry" && !byId.has(id));
  if (lost.length) console.log(`recorded, no longer on the list: ${lost.join(", ")}`);
  const all = [...new Set([...errors, ...wrong])];
  for (const e of all) console.error(e);
  console.log(`${list.length} problems (${list.filter((p) => p.check === "lean").length} Lean, ${list.filter((p) => p.check === "file").length} file), ${existing.length} already on the site, ${all.length} errors`);
  if (all.length) return 1;
  const same = JSON.stringify(list) === JSON.stringify(was.list.problems);
  const updated = same && was.list.updated ? was.list.updated : new Date().toISOString().slice(0, 10);
  const texts = [[files.problems, showProblems(updated, list)], [files.meta, `${JSON.stringify(metaOf(list))}\n`],
    [files.existing, `{"problems":[\n${lines(existing)}\n]}\n`], [RECORD, show(rec)]];
  if (folder) { fs.mkdirSync(DIR, { recursive: true }); for (const [f, t] of texts) fs.writeFileSync(f, t); return 0; }
  const behind = texts.filter(([f, t]) => !fs.existsSync(f) || fs.readFileSync(f, "utf8") !== t).map(([f]) => path.relative(ROOT, f));
  if (behind.length) { console.error(`not up to date: ${behind.join(", ")}`); return 1; }
  return 0;
}
if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) process.exit(main(process.argv.slice(2)));
