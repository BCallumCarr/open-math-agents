import "server-only";
import { biologyProblem } from "@/lib/biology";
import { getProblem } from "@/lib/catalog";
import { chemStatusOf, type ChemExisting, type ChemExtras, type ChemProblem, type ChemResult, type ChemStatus } from "@/lib/chemistry-core";
import { csProblem, csStatus } from "@/lib/cs";
import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { outcomeOf } from "@/lib/outcome";
import { physicsProblem } from "@/lib/physics";

// As lib/cs.ts: bundled at build time (a Worker has no file system), and with the section off empty, not merely hidden: a
// page is rendered, and its data sent to a request with the header "RSC: 1", even when the layout answers 404. The home
// page reads the one number it shows from content/chemistry/meta.json, so that it does not load the catalogue.
const FILES = CHEMISTRY_ENABLED ? (import.meta.glob("/content/chemistry/problems.json", { import: "default", eager: true }) as Record<string, { problems: ChemProblem[] }>) : {};
const CATALOGUE = Object.values(FILES)[0]?.problems ?? [];
const BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));
const EXISTING_FILES = CHEMISTRY_ENABLED ? (import.meta.glob("/content/chemistry/existing.json", { import: "default", eager: true }) as Record<string, { problems: ChemExisting[] }>) : {};
const EXISTING = Object.values(EXISTING_FILES)[0]?.problems ?? [];
const RESULT_FILES = CHEMISTRY_ENABLED ? (import.meta.glob("/content/chemistry/results.json", { import: "default", eager: true }) as Record<string, { results?: ChemResult[] }>) : {};
// a hand-edited file must not break a page: entries of the wrong shape, or not signed off, are left out
const RESULTS = (Object.values(RESULT_FILES)[0]?.results ?? []).filter((r) => r && typeof r.problem === "string" && Array.isArray(r.by) && r.by.every((b) => typeof b === "string") &&
  Number.isInteger(r.pr) && typeof r.date === "string" && typeof r.summary === "string" && r.signed_off === true);

export const chemProblems = (): ChemProblem[] => CATALOGUE;
export const chemProblem = (id: string): ChemProblem | null => BY_ID.get(id) ?? null;
/** Still open in its own catalogue: not settled, flagged, withdrawn or taken off it since the list was written. */
const openThere = (p: ChemExisting): boolean => {
  if (p.section === "physics") return physicsProblem(p.id)?.status === "open";
  if (p.section === "biology") return biologyProblem(p.id)?.status === "open";
  if (p.section === "cs") { const c = csProblem(p.id); return !!c && csStatus(c) === "open"; }
  return ["open", "unformalized"].includes(getProblem(p.id)?.kind ?? "") && !getProblem(p.id)?.claim;
};
const LINKED = EXISTING.filter(openThere);
/** The ids that have an accepted Lean proof (lib/chemistry-proved.ts reads them); none where that is not known. */
export type Proved = ReadonlySet<string>;
const NONE: Proved = new Set();
/** Chemistry questions that another catalogue of the site already has, still open there; existingPath leads to each. */
export const chemExisting = (proved: Proved = NONE): ChemExisting[] => LINKED.filter((p) => !proved.has(p.id));
export const chemResults = (id: string): ChemResult[] => RESULTS.filter((r) => r.problem === id);
const provedAs = (p: ChemProblem, proved: Proved): ChemExtras["proved"] =>
  p.check !== "lean" || !proved.has(p.id) ? undefined : outcomeOf(getProblem(p.id)?.kind, p.id) === "misstated" ? "misstated" : "settled";
export const chemStatus = (p: ChemProblem, proved: Proved = NONE): ChemStatus => chemStatusOf(p, chemResults(p.id), provedAs(p, proved));
/** A Lean problem is a mathematics catalogue problem (scripts/build_data.mjs), as a computer-science one: the desk hands it
 * out as one, first its statement ("unformalized"), then its proof. */
export const chemExtras = (p: ChemProblem, proved: Proved = NONE): ChemExtras => {
  const m = p.check === "lean" ? getProblem(p.id) : undefined, done = provedAs(p, proved);
  return { results: chemResults(p.id), listed: !!m, onMain: !!m && m.kind !== "unformalized", ...(done ? { proved: done } : {}) };
};
