"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";

/** One row of the computer-science listing, prepared on the server (plain-text title and excerpt). */
export type CsRow = {
  id: string;
  title: string;
  excerpt: string;
  field: string;
  check: string;
  difficulty: string;
  /** Lean problems: where the formal statement stands; files: who checks the answer */
  lean?: string;
  /** set when the problem is no longer open */
  status?: string;
};

const PAGE = 40;

/** The computer-science catalogue, in the visual language of components/PhysicsList.tsx (same classes). Filtering is
 * local; rows are drawn forty at a time, so that the page stays light. The chemistry page uses it too (app/chemistry/page.tsx),
 * with its own address (`base`) and search words. */
export default function CsList({ rows, checks, fields, difficulties, base = "/cs", search }: { rows: CsRow[]; checks: [string, string][]; fields: string[]; difficulties: [string, string][]; base?: string; search?: { placeholder: string; label: string } }) {
  const [q, setQ] = useState("");
  const [check, setCheck] = useState("all");
  const [field, setField] = useState("all");
  const [difficulty, setDifficulty] = useState("all");
  const [n, setN] = useState(PAGE);
  const texts = useMemo(() => rows.map((r) => `${r.title} ${r.excerpt} ${r.field} ${r.id}`.toLowerCase()), [rows]);
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r, i) => (check === "all" || r.check === check) && (field === "all" || r.field === field) &&
      (difficulty === "all" || r.difficulty === difficulty) && words.every((w) => texts[i].includes(w)));
  }, [rows, texts, q, check, field, difficulty]);
  const pick = (set: (v: string) => void) => (v: string) => { set(v); setN(PAGE); };
  const label = (list: [string, string][], k: string) => list.find(([v]) => v === k)?.[1] ?? k;

  return (
    <div>
      <div className="searchbar phys-search cs-search">
        <input className="input q" type="search" placeholder={search?.placeholder ?? "Search: sorting network, quantum…"}
          value={q} onChange={(e) => pick(setQ)(e.target.value)} aria-label={search?.label ?? "Search computer-science problems"} />
        <select className="select" value={field} onChange={(e) => pick(setField)(e.target.value)} aria-label="Field">
          <option value="all">All fields</option>
          {fields.map((f) => <option key={f} value={f}>{f}</option>)}
        </select>
        <select className="select" value={difficulty} onChange={(e) => pick(setDifficulty)(e.target.value)} aria-label="Difficulty">
          <option value="all">Any difficulty</option>
          {difficulties.map(([k, l]) => <option key={k} value={k}>{l}</option>)}
        </select>
      </div>
      <div className="tabs" role="group" aria-label="Kind of check">
        {checks.map(([k, l]) => (
          <button key={k} type="button" className="tab" aria-pressed={check === k} onClick={() => pick(setCheck)(k)}>
            {l} · {rows.filter((r) => r.check === k).length.toLocaleString("en-US")}
          </button>
        ))}
        <button type="button" className="tab" aria-pressed={check === "all"} onClick={() => pick(setCheck)("all")}>Everything</button>
      </div>
      <div className="count" aria-live="polite">{`${shown.length.toLocaleString("en-US")} result${shown.length === 1 ? "" : "s"}`}</div>
      <div className="results">
        {shown.slice(0, n).map((r) => (
          <Link key={r.id} className="row phys-row cs-row" href={`${base}/p/${r.id}`}>
            <div>
              <h3>{r.title}</h3>
              <p>{r.excerpt}</p>
              <div className="meta">
                <span className="badge open" title="How an answer is checked">{r.check === "lean" ? "Lean proof" : "File"}</span>
                <span className="badge">{r.field}</span>
                {r.status ? <span className="badge">{r.status}</span> : null}
                {r.lean ? <span className="badge known">{r.lean}</span> : null}
              </div>
            </div>
            <div className="side"><span className="badge" title="Difficulty, an estimate">{label(difficulties, r.difficulty)}</span></div>
          </Link>
        ))}
        {shown.length === 0 ? (
          <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter. <button type="button" className="linkbtn" onClick={() => { setQ(""); setCheck("all"); setField("all"); setDifficulty("all"); setN(PAGE); }}>Clear the filters</button></p></div></div>
        ) : null}
      </div>
      {shown.length > n ? <button type="button" className="btn more cs-more" onClick={() => setN(n + PAGE)}>Show {Math.min(PAGE, shown.length - n)} more</button> : null}
    </div>
  );
}
