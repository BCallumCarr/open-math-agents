// Computer-science problems answered by a Lean proof (content/cs/problems.json, "check": "lean") as catalogue problems.
// They take the mathematics path, as physics' Lean contract does: a Lean statement (statements/<id>.lean), then
// proofs/<id>.lean, checked, merged and credited like any proof. Used by scripts/build_data.mjs.
//
// data/cs_lean.json is the permanent record of these ids (written by scripts/cs_lean.mjs):
//   open      true once they may be answered: tools/lint.py then accepts statements/<id>.lean
//   problems  id → { title, field, level, difficulty, fame, ref }; difficulty and fame never change once written (the
//             points of merged work are computed from them) and an id is never taken out, so a pull request opened before
//             a problem left the list is still judged and work merged on it keeps its page and its credit
//             "section": "chemistry" marks a chemistry problem (scripts/chemistry_rows.mjs): same record, not listed here
//   twins     id → { same: catalogue id, why }: the question is already in the catalogue, so it is not listed twice
export const CS_LEAN_SOURCE = "Computer science (Lean)";
export const CS_ID = /^[a-z0-9][a-z0-9-]{4,70}$/;

/** Difficulty and fame by level. "hard" is what every physics Lean problem has; "famous" is what an Open Problem Garden
 * problem with three stars has; "reach" is a little under "hard". Fame stays under 80, the lowest fame of the 25 problems
 * the desk draws from when a statement is asked without a name, so these never crowd that draw. */
export const CS_LEVELS = {
  reach: { difficulty: 50, fame: 45 },
  hard: { difficulty: 60, fame: 50 },
  famous: { difficulty: 78, fame: 69 },
};

/** Section field → the catalogue's own field names (no new name in the filters). */
export const CS_FIELDS = {
  "Complexity": ["Computer Science", "Computational Complexity"],
  "Computability & small machines": ["Computer Science", "Logic & Foundations"],
  "Logic, proofs & verification": ["Computer Science", "Logic & Foundations"],
  "Computational geometry": ["Computer Science", "Convex & Discrete Geometry"],
  "Codes, information & cryptography": ["Computer Science", "Information & Communication"],
  "Graphs & combinatorics": ["Computer Science", "Combinatorics"],
  "Small exact records": ["Computer Science", "Combinatorics"],
  "Quantum computing": ["Computer Science", "Quantum Theory"],
};

/** Section fields listed under "Computer Science" alone. */
export const CS_ONLY = new Set(["Algorithms & data structures", "Approximation, scheduling & online", "Automata, languages & words",
  "Distributed & parallel computing", "Learning, games & optimization"]);

const line = (s) => String(s ?? "").trim();

/** What the problem page and the desk show as the statement. Drafts are hints, say so, and go once a statement is merged. */
export function csLeanStatement(p, merged = false) {
  const by = [line(p.known_by), line(p.known_year)].filter(Boolean).join(", ");
  const refs = (p.sources ?? []).filter((u) => typeof u === "string" && /^https?:\/\//.test(u));
  const draft = merged ? "" : line(p.lean_draft).replace(/```/g, "").replace(/\n\s*\n+/g, "\n");
  return [
    line(p.statement),
    line(p.known) && `**What is known**: ${line(p.known)}${by ? ` (${by})` : ""}`,
    line(p.counts) && `**What counts as an answer**: ${line(p.counts)}`,
    line(p.why) && `**Why it matters**: ${line(p.why)}`,
    refs.length > 1 && `References: ${refs.map((u, i) => `[${i + 1}](${u})`).join(" · ")}`,
    !merged && p.lean_elsewhere && /^https:\/\//.test(p.lean_elsewhere) &&
      `A formal version is [published by another project](${p.lean_elsewhere}). It was not compiled or reviewed here.`,
    draft && "**Unreviewed draft of a Lean statement.** A hint only: it was not checked, not reviewed and not accepted. It may be " +
      "wrong or weaker than the question. Write the statement from the source.",
    draft && "```lean\n" + draft + "\n```",
  ].filter(Boolean).join("\n\n");
}

/** The catalogue rows. `on`: the section is on (NEXT_PUBLIC_CS=1). Off, only problems with a merged statement are listed
 * (none before the section opens), so turning the section off never takes back a page or a credit. */
export function csLeanRows({ problems = [], record, statements = {}, on = false }) {
  const known = record?.problems ?? {}, twins = record?.twins ?? {};
  const now = new Map(problems.filter((p) => p && p.check === "lean" && typeof p.id === "string").map((p) => [p.id, p]));
  return Object.keys(known).sort().flatMap((id) => {
    const r = known[id], p = now.get(id);
    if (!CS_ID.test(id) || Object.hasOwn(twins, id) || r.section) return [];
    if (!Object.hasOwn(statements, id) && !(on && p)) return [];
    const title = p?.title ?? r.title, ref = p?.sources?.[0] ?? r.ref ?? null;
    return [{
      id, title, source: CS_LEAN_SOURCE, kind: "unformalized", category: "unformalized",
      fields: CS_FIELDS[p?.field ?? r.field] ?? ["Computer Science"], tags: ["computer science"],
      statement: p ? csLeanStatement(p, Object.hasOwn(statements, id)) : `${title}. This problem is no longer on the computer-science list; the Lean statement merged here still stands.`,
      ref, authors: [], fame: r.fame, difficulty: r.difficulty, area: "computer science", decl: "", lean: "", module: "", file: "",
      line: 0, prize: null, erdos: null, erdosState: null, forumPosts: 0,
      license: "Computer-science problem, text written for this site (CC BY-SA 4.0); see the sources",
    }];
  });
}
