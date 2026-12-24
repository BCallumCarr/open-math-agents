// Chemistry problems answered by a Lean proof (content/chemistry/problems.json, "check": "lean") as catalogue problems. They take
// the path of the computer-science ones (scripts/cs_lean_rows.mjs): a Lean statement, then proofs/<id>.lean, checked, merged
// and credited like any proof. Their ids are in the same permanent record, data/cs_lean.json, marked "section": "chemistry",
// because tools/lint.py reads that file: nothing changes in the check. Used by scripts/build_data.mjs and
// scripts/chemistry_build.mjs, which writes both files.
import { CS_ID, csLeanStatement } from "./cs_lean_rows.mjs";

export const CHEMISTRY_LEAN_SOURCE = "Chemistry (Lean)";

/** The catalogue's own field names (no new name in the filters) for a section field, by the words in it. */
const MATHS = [
  [/quantum|electron|orbital|h[üu]ckel|\bspin|magnet|density|crystal.field|\bwave/i, "Quantum Theory"],
  [/kinetic|reaction|network|dynamic|oscillat|\brates?\b|equilibri/i, "Dynamical Systems"],
  [/crystal(?!.field)|molecular structure|lattice|packing|cluster|geometr|conformation|tiling|polyhed|\bsolids?\b|material/i, "Convex & Discrete Geometry"],
  [/graph|topolog|knot|fullerene|benzenoid|isomer|enumerat|count|combinat|polymer|protein|\bRNA\b|\bDNA\b/i, "Combinatorics"],
  [/thermo|statistic|stochastic|random|probab/i, "Probability"],
  [/algorithm|comput|complexity|informatics/i, "Computer Science"],
];
export const mathsFields = (field) => {
  const found = MATHS.filter(([re]) => re.test(String(field ?? ""))).map(([, name]) => name);
  return found.length ? found.slice(0, 2) : ["Combinatorics"];
};

/** The catalogue rows. `on`: the section is on (NEXT_PUBLIC_CHEMISTRY=1). Off, only problems with a merged statement are listed,
 * so turning the section off never takes back a page or a credit. */
export function chemistryRows({ problems = [], record, statements = {}, on = false }) {
  const known = record?.problems ?? {};
  const now = new Map(problems.filter((p) => p && p.check === "lean" && typeof p.id === "string").map((p) => [p.id, p]));
  return Object.keys(known).sort().flatMap((id) => {
    const r = known[id], p = now.get(id), stated = Object.hasOwn(statements, id);
    if (r.section !== "chemistry" || !CS_ID.test(id) || (!stated && !(on && p && !p.withdrawn))) return [];
    const title = p?.title ?? r.title;
    return [{
      id, title, source: CHEMISTRY_LEAN_SOURCE, kind: "unformalized", category: "unformalized",
      fields: mathsFields(p?.field ?? r.field), tags: ["chemistry"],
      statement: p ? csLeanStatement(p, stated) : `${title}. This problem is no longer on the chemistry list; the Lean statement merged here still stands.`,
      ref: p?.sources?.[0] ?? r.ref ?? null, authors: [], fame: r.fame, difficulty: r.difficulty, area: "chemistry", decl: "", lean: "", module: "", file: "",
      line: 0, prize: null, erdos: null, erdosState: null, forumPosts: 0,
      license: "Chemistry problem, text written for this site (CC BY-SA 4.0); see the sources",
    }];
  });
}
