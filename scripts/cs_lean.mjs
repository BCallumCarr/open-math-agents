#!/usr/bin/env node
// Keeps data/cs_lean.json, the permanent record of the computer-science problems answered by a Lean proof
// (scripts/cs_lean_rows.mjs says what it holds and why), in step with content/cs/problems.json.
//   node scripts/cs_lean.mjs            check only: exit 1 and say what is wrong
//   node scripts/cs_lean.mjs --update   add the new problems, refresh titles and links; once open, never removes an
//                                       id, never changes a difficulty or a fame already written
//   node scripts/cs_lean.mjs --update --open   also let answers in ("open": true, for the day the section opens)
// A new problem whose id, or whose title, is already in the mathematics catalogue is refused: rename it, or write it
// under "twins" (the same question: it is not listed twice), or its id under "distinct" (same title, another question).
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import zlib from "node:zlib";
import { CS_FIELDS, CS_ID, CS_LEVELS, CS_ONLY } from "./cs_lean_rows.mjs";

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const FILE = path.join(ROOT, "data", "cs_lean.json");
const J = (...f) => JSON.parse(fs.readFileSync(path.join(ROOT, ...f), "utf8"));

/** Lean namespaces and file names are made from the id with every other character turned into "_" (tools/lint.py ssan). */
export const san = (id) => id.toLowerCase().replace(/[^a-z0-9]/g, "_");
export const plain = (t) => String(t ?? "").toLowerCase().normalize("NFKD").replace(/[^\p{L}\p{N}]+/gu, " ").trim();

/** Every id and title already taken, except by this record itself (`except`: nor by that section's own list;
 * `proposals` false: the community proposals left out). */
export function takenProblems(except = "cs", proposals = true) {
  const out = [];
  for (const p of J("data", "catalog.json").problems) out.push([p.id, p.title]);
  for (const p of J("data", "extra.json").problems) out.push([p.id, p.title]);
  for (const r of J("data", "extra2.json").rows) out.push([r[0], r[1]]);
  for (const r of JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(ROOT, "data", "extra3.json.gz"))).toString("utf8")).rows) out.push([`mo-${r[0]}`, r[1]]);
  for (const d of [...(proposals ? [["content", "proposals"]] : []), ["content", "physics", "problems"], ["content", "biology", "problems"]]) {
    const dir = path.join(ROOT, ...d);
    if (!fs.existsSync(dir)) continue;
    for (const f of fs.readdirSync(dir)) if (f.endsWith(".json")) { const p = J(...d, f); out.push([p.id ?? f.slice(0, -5), p.title]); }
  }
  // the other sections kept in one file
  for (const s of ["cs", "chemistry"]) {
    const f = path.join(ROOT, "content", s, "problems.json");
    if (s !== except && fs.existsSync(f)) for (const p of J("content", s, "problems.json").problems) out.push([p.id, p.title]);
  }
  return out;
}

/** The new record and what is wrong with it. Until the section opens nobody can have worked on a problem, so the record is
 * written afresh from the list; from then on it only grows. Pure: the test calls it with toy lists. */
export function updateRecord(old, problems, taken) {
  const errors = [], added = [], gone = [];
  const rec = { about: old?.about ?? "", open: old?.open === true, twins: old?.twins ?? {}, distinct: old?.distinct ?? [], problems: old?.open === true ? { ...old.problems } : {} };
  const ids = new Map(taken.map(([id]) => [san(id), id])), titles = new Map(taken.map(([id, t]) => [plain(t), id]));
  const lean = problems.filter((p) => p.check === "lean");
  const now = new Set(lean.map((p) => p.id));
  const mine = new Map(Object.keys(rec.problems).map((id) => [san(id), id]));
  for (const p of lean) {
    if (Object.hasOwn(rec.twins, p.id)) continue;
    if (!CS_ID.test(p.id)) { errors.push(`${p.id}: an id is 5 to 71 small letters, digits and dashes`); continue; }
    const level = CS_LEVELS[p.difficulty];
    if (!level) { errors.push(`${p.id}: unknown difficulty ${p.difficulty}`); continue; }
    if (!Object.hasOwn(CS_FIELDS, p.field) && !CS_ONLY.has(p.field)) { errors.push(`${p.id}: unknown field ${p.field}`); continue; }
    if (ids.has(san(p.id))) { errors.push(`${p.id}: the id is taken by ${ids.get(san(p.id))}`); continue; }
    if (mine.has(san(p.id)) && mine.get(san(p.id)) !== p.id) { errors.push(`${p.id}: too close to the id ${mine.get(san(p.id))}`); continue; }
    const had = rec.problems[p.id];
    if (had?.section) { errors.push(`${p.id}: recorded as a ${had.section} problem`); continue; }
    if (!had && titles.has(plain(p.title)) && !rec.distinct.includes(p.id)) { errors.push(`${p.id}: same title as ${titles.get(plain(p.title))}`); continue; }
    if (!had) added.push(p.id);
    mine.set(san(p.id), p.id);
    rec.problems[p.id] = {
      title: p.title, field: p.field, level: had?.level ?? p.difficulty,
      difficulty: had?.difficulty ?? level.difficulty, fame: had?.fame ?? level.fame, ref: p.sources?.[0] ?? null,
    };
  }
  for (const id of Object.keys(rec.problems)) if (!now.has(id) && !rec.problems[id].section) gone.push(id);
  const every = new Set(taken.map(([id]) => id));
  for (const [id, t] of Object.entries(rec.twins)) {
    if (!every.has(t.same)) errors.push(`twins ${id}: ${t.same} is not in the catalogue`);
    if (Object.hasOwn(rec.problems, id)) errors.push(`twins ${id}: already recorded as its own problem; a recorded id cannot become a twin`);
  }
  return { rec, errors, added, gone };
}

/** One problem per line, sorted, so that a diff shows only what changed. */
export function show(rec) {
  const lines = (o) => Object.keys(o).sort().map((k) => `  ${JSON.stringify(k)}: ${JSON.stringify(o[k])}`).join(",\n");
  return `{\n"about": ${JSON.stringify(rec.about)},\n"open": ${rec.open},\n"twins": {\n${lines(rec.twins)}\n},\n"distinct": ${JSON.stringify([...rec.distinct].sort())},\n"problems": {\n${lines(rec.problems)}\n}\n}\n`;
}

function main(args) {
  const old = fs.existsSync(FILE) ? JSON.parse(fs.readFileSync(FILE, "utf8")) : null;
  const { rec, errors, added, gone } = updateRecord(old, J("content", "cs", "problems.json").problems, takenProblems());
  if (args.includes("--open")) rec.open = true;
  for (const e of errors) console.error(e);
  console.log(`${Object.values(rec.problems).filter((r) => !r.section).length} recorded, ${added.length} new, ${gone.length} no longer on the list, ${Object.keys(rec.twins).length} already in the catalogue, open: ${rec.open}`);
  if (errors.length) return 1;
  const text = show(rec);
  if (args.includes("--update")) { fs.writeFileSync(FILE, text); return 0; }
  if (!old || text !== show(old)) { console.error("data/cs_lean.json is not up to date: node scripts/cs_lean.mjs --update"); return 1; }
  return 0;
}
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) process.exit(main(process.argv.slice(2)));
