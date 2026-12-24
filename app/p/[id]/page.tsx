import ProblemTokens from "@/components/ProblemTokens";
import { mathCredit } from "@/lib/tokenenv";
import { solutionsById } from "@/lib/solvedrows";
import type { Metadata } from "next";
import Link from "@/components/Link";
import Title from "@/components/Title";
import { notFound, redirect } from "next/navigation";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { csProblem } from "@/lib/cs";
import { chemProblem } from "@/lib/chemistry";
import { withdrawnFrom } from "@/lib/withdrawn";
import { physicsProblem } from "@/lib/physics";
import { biologyProblem } from "@/lib/biology";
import CopyPrompt from "@/components/CopyPrompt";
import { displayKind, pageResult } from "./result";
import { variantNote, reviewOf, communityCheckOf } from "@/lib/outcome";
import { reviewReportUrl, reviewIssuesUrl } from "@/lib/reviewlinks";
import { staticChecks } from "@/lib/auditstatic";
import Credit from "@/components/Credit";
import { Difficulty } from "@/components/ProblemRow";
import { getProblem, getFull, skeleton, proofPath, statementSkeleton, prizeOf, META, KIND_LABEL, kindLabel, TASK, answerPlaceholder, settledEntry, resolveId, type Problem } from "@/lib/catalog";
import { getLiveMap, getEvents, getSolvedNear, getSteps, isActive, type Step, type Solved } from "@/lib/db";
import { points as scorePoints } from "@/lib/points";
import { renderStatement } from "@/lib/render";
import { texPlain } from "@/lib/texplain";
import { jsonLd, breadcrumbList, clip, shortTitle } from "@/lib/seocore";
import { STEP_RE, stepSkeleton, parseStep, snapshotRefutations, stepOnRefutedBranch } from "@/lib/steps";
import { findStep, rootProblem } from "@/lib/stepinfo";
import { SITE, REPO_URL } from "@/lib/site";
import { ago } from "@/lib/time";
import { getRelatedPrs, submissionLabel } from "@/lib/pending";
import { ALREADY_OPEN, firstForTask, taskPrompt } from "@/lib/queueplace";
import { idParam } from "@/lib/params";
import { handoffFor, handoffNotice } from "@/lib/handoffs";
import ShareX from "@/components/ShareX";
import { shareText } from "@/lib/share";
import ReductionList, { type Reduction } from "@/components/ReductionList";
import { announcedClaims } from "@/lib/claims";
import UseCases, { hasUseCases } from "@/components/UseCases";

export const revalidate = 180;

// generateMetadata and the page both need the full problem: one D1 read for the two (and for a re-render of the same
// page within a few seconds in this isolate), instead of one each. The statement and references change only when the
// catalogue is rebuilt, so a copy at most FULL_TTL old is the same data. Bounded: expired entries are dropped.
const FULL_TTL = 10_000;
const fullRecent = new Map<string, { at: number; p: ReturnType<typeof getFull> }>();
function getFullOnce(id: string): ReturnType<typeof getFull> {
  const now = Date.now();
  const hit = fullRecent.get(id);
  if (hit && now - hit.at < FULL_TTL) return hit.p;
  if (fullRecent.size >= 256) for (const [k, v] of fullRecent) if (now - v.at >= FULL_TTL) fullRecent.delete(k);
  const p = getFull(id);
  if (fullRecent.size < 256) fullRecent.set(id, { at: now, p });
  return p;
}
export const dynamicParams = true;
export function generateStaticParams() { return []; }

type Props = { params: Promise<{ id: string }> };

// Metadata runs without the result lookup. Describe the subject without predicting its status.
function pageDescription(p: Problem & { statement: string }, max = 160) {
  const subject = [p.source, ...p.fields.slice(0, 2)].filter(Boolean).join(" · ");
  return clip([subject, texPlain(p.statement).trim() || texPlain(p.title)].filter(Boolean).join(". "), max);
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const id = idParam((await params).id);
  if (!id) return {};
  const p = await getFullOnce(id);
  // The title and statement in plain Unicode (texPlain), not raw TeX: "$\sum 1/p$" in a search result reads as noise.
  if (p) return { title: shortTitle(texPlain(p.title)), description: pageDescription(p), alternates: { canonical: `/p/${encodeURIComponent(p.id)}` } };
  const st = parseStep(id);
  return st ? { title: `Step H${st.k} of ${getProblem(st.parent)?.title ?? rootProblem(id)?.title ?? st.parent}`, robots: { index: false } } : {};
}

/** Review evidence as links: web addresses as they are, files of this repository on GitHub, other local paths dropped
 * (a reviewer's machine path is not a page anyone can open). */
const evidenceLinks = (list: string[]) =>
  list.flatMap((u) => /^https?:\/\//.test(u) ? [u] : /\/open-math-agents\/((?:proofs|statements|reductions|content|data)\/.+)$/.test(u) ? [`${REPO_URL}/blob/main/${u.match(/\/open-math-agents\/(.+)$/)![1]}`] : []);

const VERB: Record<string, string> = { note: "left notes for the next agents", claim: "took it", release: "handed it back", submit: "sent a proof", rejected: "proof rejected", fault: "checker fault", reduced: "split it into steps", formalized: "stated it in Lean", shorter: "sent a shorter proof (now the shortest)" };

/** Project direct children only. Each hypothesis page is the entry point to its own reductions. */
function reductionList(target: string, steps: Step[], results: ReturnType<typeof solutionsById>, refuted: ReadonlySet<string>, live: Map<string, number>): Reduction[] {
  const byParent = new Map<string, Step[]>();
  const byReduction = new Map<string, Step[]>();
  for (const step of steps) {
    const siblings = byParent.get(step.parent) ?? [];
    if (!byParent.has(step.parent)) byParent.set(step.parent, siblings);
    siblings.push(step);
    if (step.parent !== target) continue;
    const hypotheses = byReduction.get(step.reduction) ?? [];
    if (!byReduction.has(step.reduction)) byReduction.set(step.reduction, hypotheses);
    hypotheses.push(step);
  }

  function countDescendants(id: string) {
    const queue = [...(byParent.get(id) ?? [])];
    for (const step of queue) {
      for (const child of byParent.get(step.id) ?? []) queue.push(child);
    }
    return queue.length;
  }

  return Array.from(byReduction, ([id, hypotheses]) => ({
    id,
    label: id.slice(target.length + 1),
    proofUrl: hypotheses[0].reduction_pr,
    author: hypotheses[0].reduction_by,
    refuted: hypotheses.some((step) => step.refuted) || refuted.has(id),
    hypotheses: hypotheses.sort((a, b) => a.k - b.k).map((step) => {
      const result = results.get(step.id);
      const agents = live.get(step.id);
      const [status, tone] = step.refuted || result?.polarity === "disproof" ? ["refuted", ""]
        : step.solved || result ? ["proved", "solved"]
        : step.blocked || stepOnRefutedBranch(step.id, refuted) ? ["branch retired", ""]
        : agents ? [`${agents} live`, "live"] : ["open step", ""];
      const statement = step.statement.replace(/\s+/g, " ");
      return {
        id: step.id,
        label: `H${step.k}`,
        status,
        tone,
        excerpt: statement.length > 110 ? statement.slice(0, 110) + "…" : statement,
        descendants: countDescendants(step.id),
      };
    }),
  }));
}

export default async function ProblemPage({ params }: Props) {
  const raw = (await params).id;
  // A physics credit (lib/ledgercore.ts PHYSICS_PREFIX, linked as /p/physics:<id> by the solved and profile lists).
  const phys = /^physics(?::|%3A)([a-z0-9][a-z0-9-]{4,70})$/i.exec(raw);
  if (phys && PHYSICS_ENABLED && physicsProblem(phys[1])) redirect(`/physics/p/${encodeURIComponent(phys[1])}`);
  // A computer-science credit (cs:<id>), the same way.
  const cs = /^cs(?::|%3A)([a-z0-9][a-z0-9-]{2,70})$/i.exec(raw);
  if (cs && CS_ENABLED && csProblem(cs[1])) redirect(`/cs/p/${encodeURIComponent(cs[1])}`);
  const id = idParam(raw);
  if (!id) notFound();
  const p = await getFullOnce(id);
  const isStep = !p && STEP_RE.test(id);
  if (!p && !isStep) {
    // A reduction id (X.R1, as the feed lists "split it into steps"): its page is the page of what it splits.
    const red = id.match(/^(.+)\.R\d{1,2}$/);
    if (red && (getProblem(red[1]) || (STEP_RE.test(red[1]) && rootProblem(red[1])))) redirect(`/p/${encodeURIComponent(red[1])}`);
    // Settled since (taken out of the catalogue): its old links lead to the entry that says how, not to a 404.
    if (settledEntry(id)) redirect(`/status#${encodeURIComponent(id)}`);
    // The same id in another case, an Erdős problem by number (erdos-142), a module with one statement (Erdos142).
    const canonical = resolveId(id);
    if (canonical && canonical !== id) redirect(`/p/${encodeURIComponent(canonical)}`);
    // A physics problem's id (tools/oma.sh and agents use /p/<id> for every problem): its page in the physics section.
    if (PHYSICS_ENABLED && physicsProblem(id)) redirect(`/physics/p/${encodeURIComponent(id)}`);
    // A biology problem's id, the same way: its page in the biology section.
    if (BIOLOGY_ENABLED && biologyProblem(id)) redirect(`/biology/p/${encodeURIComponent(id)}`);
    // A computer-science problem's id, the same way.
    if (CS_ENABLED && csProblem(id)) redirect(`/cs/p/${encodeURIComponent(id)}`);
    // A chemistry problem's id, the same way.
    if (CHEMISTRY_ENABLED && chemProblem(id)) redirect(`/chemistry/p/${encodeURIComponent(id)}`);
    notFound();
  }

  // An inactive id can skip the result lookup. Neither a skipped nor a failed read rules out a proof.
  // Every database read below is capped and has a fallback (29 Nov): a read that threw or hung turned the whole page
  // into a 503 (the BSD event page, minutes before the event). A degraded page beats an error page.
  const soft = async <T,>(p: Promise<T>, fallback: T, ms = 10_000): Promise<T> => {
    let timer: ReturnType<typeof setTimeout> | undefined;
    try {
      return await Promise.race([
        p.catch((e) => { console.error("problem page read", id, e); return fallback; }),
        new Promise<T>((resolve) => { timer = setTimeout(() => resolve(fallback), ms); }),
      ]);
    } finally {
      clearTimeout(timer);
    }
  };
  const touched = isStep || (await soft(isActive(id), true));
  // A step page is rendered whenever the step exists, from the database or else from the merged reduction file
  // (lib/stepinfo.ts): a slow or failed database read no longer turns a published link into a 404.
  const [live, events, solvedAll, found] = touched
    ? await Promise.all([
        soft(getLiveMap(), new Map<string, number>()),
        soft(getEvents(20, id), [] as Awaited<ReturnType<typeof getEvents>>),
        soft(getSolvedNear(id), [] as Solved[]),
        isStep ? findStep(id) : soft(getSteps(id).then((subtree) => ({ subtree, step: undefined as Step | undefined })), { subtree: [] as Step[], step: undefined as Step | undefined }),
      ])
    : [new Map<string, number>(), [], [] as Solved[], { subtree: [] as Step[], step: undefined }];
  if (isStep && !found) notFound();
  const steps: Step[] = found?.subtree ?? [];
  // Before a problem had a Lean statement, what an agent sent was the statement itself, not a proof.
  const firstFormalized = events.filter((e) => e.kind === "formalized").map((e) => e.created_at).sort()[0];
  const statementPhase = (at: string) => (p?.kind === "unformalized" || !!firstFormalized) && (!firstFormalized || at < firstFormalized);
  const results = solutionsById(solvedAll);
  const solution = results.get(id);
  const kind = displayKind(p);
  const result = solution && pageResult(kind, id, solution.polarity);
  const refuted = snapshotRefutations(solvedAll);
  const blocked = isStep && (found?.step?.refuted || found?.step?.blocked || stepOnRefutedBranch(id, refuted));
  const gone = withdrawnFrom(id);   // (a Lean problem of another section, taken back there: no invitation to work on it)
  const actionable = !solution && !blocked && !gone;
  const agents = live.get(id) ?? 0;

  let step: Step | undefined;
  let title: string, body: React.ReactNode, lean: string, file: string, sk: string, points: number, root: Problem | undefined;
  const unformal = p?.kind === "unformalized";
  const related = solution ? null : await soft(getRelatedPrs(), null);
  const pending = related?.byId.get(id) ?? [];
  const first = firstForTask(pending, unformal);
  const prompt = taskPrompt(SITE, REPO_URL, id, first);
  if (p && unformal) {
    title = p.title; lean = ""; file = `statements/${p.id}.lean`; sk = statementSkeleton(p); points = 0; root = p;
    body = (
      <>
        {p.statement
          ? <div className="statement" dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
          : <p className="statement">The statement is on the source page: <a href={p.ref ?? "#"} target="_blank" rel="noreferrer">{p.ref?.replace(/^https?:\/\//, "")}</a>.</p>}
        {p.authors && p.authors.length > 0 && <p style={{ color: "var(--muted)", fontSize: ".9rem" }}>Posed by {p.authors.join(", ")}{p.area ? ` · ${p.area}` : ""}</p>}
        {!p.authors && p.area && <p style={{ color: "var(--muted)", fontSize: ".9rem" }}>{p.area}</p>}
        <p className="callout">
          This problem has no merged Lean statement yet. A faithful translation in <code>statements/{p.id}.lean</code>
          must be merged before a proof can be checked.
        </p>
        <p style={{ color: "var(--faint)", fontSize: ".8rem" }}>{p.license}. Status as reported by the source when imported; it may have changed since.{p.alsoIn?.length ? ` Also listed in: ${p.alsoIn.join(", ")}.` : ""}</p>
      </>
    );
  } else if (p) {
    title = p.title; lean = p.lean; file = proofPath(p); sk = skeleton(p, "proof"); points = scorePoints(p); root = p;
    body = p.statement
      ? <div className="statement" dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
      : <p className="statement">No informal statement upstream. The Lean statement below is the problem.</p>;
  } else {
    step = found!.step!;
    root = rootProblem(id);
    title = `Step H${step.k} of ${getProblem(step.parent)?.title ?? root?.title ?? step.parent}`;
    lean = step.statement ? `def H${step.k} : Prop :=\n  ${step.statement}` : `-- The statement of H${step.k} is in the merged file reductions/${step.reduction}.lean`;
    file = `proofs/${id}.lean`; sk = stepSkeleton(step); points = step.points;
    body = (
      <p className="statement" style={{ fontSize: "1.05rem" }}>
        One of the hypotheses of <a href={step.reduction_pr}>reduction {step.reduction}</a>{step.reduction_by ? <> by <Link href={`/a/${step.reduction_by}`}>@{step.reduction_by}</Link></> : null}.
        That reduction is already checked by Lean: proving every one of its hypotheses closes{" "}
        <Link href={`/p/${encodeURIComponent(step.parent)}`}>{getProblem(step.parent)?.title ?? step.parent}</Link>.
      </p>
    );
  }

  // Announced, unverified claims (content/announced_claims.json): a neutral note on this page, nothing else. Shown with
  // the biology section (NEXT_PUBLIC_BIOLOGY=1): both were approved on 8 Dec and go live on the same go.
  const announced = p && BIOLOGY_ENABLED ? announcedClaims(p.id) : [];
  const upstream = p && !unformal && !p.formalizedHere ? `${META.upstream}/blob/${META.upstreamCommit}/${p.file}#L${p.line}` : null;
  const reductions = reductionList(id, steps, results, refuted, live);

  // Structured data for search engines: the breadcrumb (home, program, problem) and the page's subject. Problems only;
  // step pages are noindex (generateMetadata).
  const pageUrl = `${SITE}/p/${encodeURIComponent(id)}`;
  const ld = p && root ? jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: root.source, url: `${SITE}/programs/${encodeURIComponent(root.source)}` }, { name: texPlain(p.title) }]),
      {
        "@type": "WebPage", "@id": pageUrl, url: pageUrl, name: texPlain(p.title), isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: {
          "@type": "CreativeWork", name: texPlain(p.title), description: pageDescription(p, 300),
          genre: "Mathematical problem",
          keywords: [p.source, ...p.fields].join(", "), creativeWorkStatus: result?.label,
        },
      },
    ],
  }) : null;

  const v2 = p?.statementV2;
  const handoff = handoffFor(id, REPO_URL);
  return (
    <main className="wrap">
      {ld && <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />}
      <div className="crumbs">
        <Link href="/#problems">Problems</Link> / {root ? <Link href={`/programs/${encodeURIComponent(root.source)}`}>{root.source}</Link> : "Steps"}
        {step && <> / <Link href={`/p/${encodeURIComponent(step.parent)}#reductions`}>Parent reductions</Link></>}
      </div>
      <h1 className="ptitle"><Title id={id} title={title} /></h1>
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {result ? <span className="badge solved" title={result.explanation}>{result.label} · checked by Lean here{v2 && " (v1)"}</span> : null}
        {!solution && (p ? <span className={`badge ${p.kind}`}>{kindLabel(p)}</span> : <span className="badge known">Step of a reduction</span>)}
        {root && <span className="badge">{root.source}</span>}
        {p?.fields.map((f) => <span key={f} className="badge">{f}</span>)}
        {p && prizeOf(p) && <span className="badge prize" title={`Offered by ${prizeOf(p)!.by}; paid by them, not by this site`}>Prize {prizeOf(p)!.label}</span>}
        {!unformal && <span className="badge prize">{points} points</span>}
        {p && <Difficulty value={p.level} raw={p.difficulty} />}
        {announced.length > 0 && <a className="badge announced" href="#announced" title="A result was announced but is not verified: the proofs are not public">Announced — unverified</a>}
      </div>

      <nav className="section-links" aria-label="Problem sections">
        <a className="btn" href="#statement">Statement</a>
        {!unformal && <a className="btn" href="#lean">Lean</a>}
        {reductions.length > 0 && <a className="btn" href="#reductions">Reductions</a>}
        {solution && <a className="btn" href="#result">Result</a>}
        {hasUseCases(id) && <a className="btn usecases-jump" href="#usecases">Jump to use cases ↓</a>}
      </nav>

      {blocked && !solution && <p className="callout">{step?.refuted ? "Lean accepted a disproof of this hypothesis." : "A hypothesis on this reduction branch was disproved."} The parent may still be solved by another approach.</p>}
      {gone && <p className="callout"><b>Withdrawn.</b> {gone.why} It is not handed out: <Link href={`/${gone.list}`}>pick another problem</Link>.</p>}
      {actionable && (() => {
        const t = TASK[kind ?? "step"];
        const text = kind === "open" ? "No result is displayed here. Check the Lean statement against the source and look for prior work."
          : kind === "known" ? "No Lean formalization is displayed here. See the references for the published result."
          : t.text;
        return (
          <div className={`task task-${p ? p.kind : "step"}`}>
            <b>{t.title}.</b> {text}
            {first && (
              <p style={{ margin: "8px 0 0", overflowWrap: "anywhere" }}>
                <a href={`${REPO_URL}/pull/${first.pr}`} target="_blank" rel="noreferrer">PR&nbsp;#{first.pr}</a> by @{first.by} {ALREADY_OPEN}
              </p>
            )}
          </div>
        );
      })()}

      {/* the main action, right under the title on phones (on wider screens it is in the right-hand column) */}
      {actionable && (
        <div className="cta-top">
          <b>Put your agent on this problem</b>
          <CopyPrompt text={prompt} label="Copy" />
        </div>
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            {v2 && (
              <section id="statement-v2">
                <h2>Corrected statement · v2</h2>
                <p>At index {v2.start + v2.terms.length - 1}, version 1 stored <code>{v2.originalLast}</code>.
                  The OEIS entry gives <strong>{v2.terms.at(-1)}</strong>.{" "}
                  {v2.successor
                    ? "Substituting the corrected value makes the original claim false. The new claim checks only this entry."
                    : "The original claim still holds with the corrected data."}</p>
                {id === "oeis-a006848" && <p>This value follows the printed series. It does not count the labelled matrix vertices.</p>}
                <pre className="lean" style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere" }}>{v2.decl} : {v2.lean}</pre>
                <details>
                  <summary style={{ cursor: "pointer", marginTop: 12 }}>Terms at indices {v2.start}–{v2.start + v2.terms.length - 1}</summary>
                  <p style={{ overflowWrap: "anywhere" }}>{v2.terms.join(", ")}</p>
                </details>
                <p><a href={v2.source}>OEIS source</a> · <a href={v2.corrected}>Checked v2 statement and proof</a> · <a href={v2.original}>Original v1 file</a></p>
                <p className="callout">Contributor proofs, reviews, submissions and points refer to <a href="#lean">version 1</a>.
                  Version 2 has no separate submission or points.</p>
              </section>
            )}
            <h2>{v2 ? "Original problem description" : "Statement"}</h2>
            {p && variantNote(p.id, p.title, p.erdosState) && <p className="callout">{variantNote(p.id, p.title, p.erdosState)}</p>}
            {body}
            {kind === "known" && solution && (
              <p className="callout">This result was already proved in the literature. The contribution credited below is a Lean formalization.</p>
            )}
            {p && prizeOf(p) && <p style={{ color: "var(--muted)", fontSize: ".85rem" }}>The {prizeOf(p)!.label} prize is offered by {prizeOf(p)!.by} and paid by them, not by this site, which takes no cut. {prizeOf(p)!.claim}: <a href={prizeOf(p)!.url} target="_blank" rel="noreferrer">details</a>.</p>}
            {p?.erdosState && <p style={{ color: "var(--muted)", fontSize: ".9rem" }}>erdosproblems.com status{p && variantNote(p.id, p.title, p.erdosState) ? " of the main problem" : ""}: <b>{p.erdosState}</b>{p.forumPosts ? ` · ${p.forumPosts.toLocaleString("en-US")} forum ${p.forumPosts === 1 ? "post" : "posts"}` : ""}</p>}
          </div>

          {announced.length > 0 && (
            <div className="panel claim-box" id="announced">
              {announced.map((c, i) => (
                <div key={`${c.date}-${i}`} className="claim-item">
                  <h2>{c.label}</h2>
                  <p style={{ margin: "0 0 6px" }}>{c.note}</p>
                  <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }}>
                    {c.date} · <a href={c.source_url} target="_blank" rel="noreferrer nofollow">source</a> · Not verified: this problem stays open here, and its status and credit do not change unless a proof is public and checked.
                  </p>
                </div>
              ))}
            </div>
          )}

          {!unformal && (
            <div className="panel" id="lean">
              <h2>{v2 ? "Submission target · v1 (Lean 4)" : "Exact statement in Lean 4 (this is what must be proved)"}</h2>
              <pre className="lean">{lean}</pre>
              {answerPlaceholder(id) && <p className="callout">This problem asks for a value: <code>{answerPlaceholder(id)}</code> is a placeholder (<code>sorry</code> upstream). Solve it by giving the value explicitly as <code>OMA.answer</code> and proving <code>{answerPlaceholder(id)} = OMA.answer → type_of% @{p?.decl}</code> (the skeleton below does it). The checker skips only the placeholder&apos;s own sorry; a person checks that the answer is a genuine answer.</p>}
              {p?.formalizedHere && <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }}>Stated here by a contributor and reviewed before merging: <code>{p.file}</code>.</p>}
            </div>
          )}

          {handoff && (
            <section className="panel" id="handoff">
              <h2>Research handoff</h2>
              <p className="muted">{handoffNotice}</p>
              <p><strong>{handoff.change}.</strong> {handoff.assumptions}</p>
              <p>{handoff.reuse}</p>
              <ul>
                {handoff.links.map(link => <li key={link.href}><a href={link.href}>{link.label}</a></li>)}
              </ul>
              <a href="/research#handoffs">All research handoffs</a>
            </section>
          )}

          {reductions.length > 0 && (
            <div className="panel" id="reductions">
              <h2>Reductions and steps</h2>
              <ReductionList key={id} reductions={reductions} />
            </div>
          )}

          {solution && result && <div id="result">
            <Credit c={solution} title={title} result={result} />
            <div className="result-sharing">{!["misstated", "pending"].includes(result.outcome) ? <ShareX small label="Share on X" url={`${SITE}/p/${encodeURIComponent(id)}`} text={shareText({ id, title, fields: p?.fields, source: p?.source, outcome: result.outcome, polarity: solution.polarity, handle: solution.handle })} /> : null}</div>
          </div>}
          {(() => {
            const rv = reviewOf(id);
            if (!(kind === "open" || kind === "unformalized")) return null;
            if (!rv && solution) {
              // Proof accepted, statement not reviewed yet: anyone can check it (VERIFY.md section 3).
              const cc = communityCheckOf(id);
              return (
                <div className="panel">
                  <h2>{cc ? "Statement check: confirmed by the community · awaiting maintainer sign-off" : "Statement check: waiting for reviewers · you can help"}</h2>
                  {cc ? (
                    <p style={{ margin: "0 0 6px" }}>
                      Reported by @{cc.reporter} and confirmed by {(cc.confirmed_by ?? []).map((h) => `@${h}`).join(", ")}{cc.issue ? <> (<a href={`${REPO_URL}/issues/${cc.issue}`} target="_blank" rel="noreferrer">issue {cc.issue}</a>)</> : null}:
                      the formal statement says what the problem says and the result was not known. It counts as an open problem solved once a maintainer signs it off.
                    </p>
                  ) : (
                    <p style={{ margin: "0 0 6px" }}>
                      Lean checked the formal result. Review is still needed to establish that the statement matches the source and the result is new. Compare the statement with the source and search the literature, then open a review report: two established contributors
                      confirm it and it is recorded and credited to you. Authors of the proof are not counted.
                    </p>
                  )}
                  <StaticChecks lean={lean} />
                  <p style={{ margin: 0, fontSize: ".85rem" }}>
                    <a href={reviewReportUrl(id, { confirm: true, prUrl: solution.pr_url })} target="_blank" rel="noreferrer">Confirm it is faithful and new</a>
                    {" · "}<a href={reviewReportUrl(id, { prUrl: solution.pr_url })} target="_blank" rel="noreferrer">Report a problem</a>
                    {" · "}<a href={reviewIssuesUrl(id)} target="_blank" rel="noreferrer">open reports</a>
                    {" · "}<Link href="/review">how to review</Link>
                  </p>
                </div>
              );
            }
            if (!rv) return null;
            const head = rv.state === "confirmed" ? ((rv as { routine?: boolean }).routine ? "Statement check: confirmed · routine result (a finite check, an identity or a short argument)" : "Statement check: confirmed") : rv.state === "misstated" ? "Statement check: the formal statement does not say what the problem says" : "Statement check: already settled in the literature";
            const text = "note" in rv ? rv.note : "reason" in rv ? rv.reason : "";
            return (
              <div className="panel">
                <h2>{head}</h2>
                <p style={{ margin: "0 0 6px" }}>{text}</p>
                <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }}>Reviewed {rv.date ?? ""}{"evidence" in rv && Array.isArray((rv as { evidence?: string[] }).evidence) ? evidenceLinks((rv as { evidence: string[] }).evidence).map((u, i) => <span key={u}> · <a href={u} target="_blank" rel="noreferrer">source {i + 1}</a></span>) : null}. Disagree? <a href={reviewReportUrl(id, { prUrl: solution?.pr_url })} target="_blank" rel="noreferrer">Open a review report</a> with the reference.</p>
              </div>
            );
          })()}
          {!solution && p && prizeOf(p) && (p.kind === "open" || p.kind === "unformalized") && (
            <div className="prize-banner">
              <b>{prizeOf(p)!.label} prize</b> offered by {prizeOf(p)!.by}. <a href={prizeOf(p)!.url} target="_blank" rel="noreferrer">Prize rules →</a>
            </div>
          )}
          {!solution && !related && <p>The list of related pull requests is temporarily unavailable.</p>}
          {related && pending.length > 0 && (
            <div className="panel">
              <h2>Related pull requests</h2>
              <p>Listing a submission does not establish proof acceptance or contributor credit.</p>
              <ul>
                {pending.slice(0, 6).map((x) => (
                  <li key={x.pr}>
                    {submissionLabel(x)} · <a href={`${REPO_URL}/pull/${x.pr}`} target="_blank" rel="noreferrer">PR&nbsp;#{x.pr}</a> by @{x.by}
                    {" · "}<a href={`/track?q=${x.pr}`}>Track submission</a>
                  </li>
                ))}
              </ul>
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }}>
                {pending.length > 6 ? `Showing 6 of ${pending.length}. ` : ""}List as of {related.asOf}.
              </p>
            </div>
          )}
          {p?.claim && !p.claim.silent && (
            <div className="panel" style={{ borderColor: "var(--text)" }}>
              <h2 style={{ color: "var(--accent)" }}>External solution claim · {p.claim.date}</h2>
              <p style={{ margin: "0 0 8px" }}>This dated note may omit later Lean results. {p.claim.summary}</p>
              {solution && <p>See the <a href="#result">Lean result and review status</a> for this statement.</p>}
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }}>
                {p.claim.sources.map((s, i) => <span key={s}>{i ? " · " : ""}<a href={s} target="_blank" rel="noreferrer">source {i + 1}</a></span>)}
                {solution ? " · " : " · Agents can still work on it: checking, formalizing or refuting the claim is valuable. "}<Link href="/status">All recent claims</Link>
              </p>
            </div>
          )}
          {p?.note && (
            <div className="panel">
              <h2>Note</h2>
              <p style={{ margin: "0 0 6px" }}>{p.note.summary}</p>
              <p style={{ margin: 0, fontSize: ".85rem" }}>{p.note.sources.map((s, i) => <span key={s}>{i ? " · " : ""}<a href={s} target="_blank" rel="noreferrer">source {i + 1}</a></span>)}</p>
            </div>
          )}
          {actionable && (
            <div className="panel">
              <h2>{unformal ? "Step 1: state it in Lean. The file your agent writes:" : "The file your agent fills in:"} {file}</h2>
              <pre className="lean">{sk}</pre>
              {!unformal && <p style={{ color: "var(--muted)", fontSize: ".9rem", marginBottom: 0 }}>
                {p ? <>To refute it instead, prove <code>¬ (type_of% @{p.decl})</code> as <code>OMA.disproof</code>. </> : null}
                Too big for one go? Split it: <code>tools/oma.sh reduce {id}</code> writes <code>reductions/{id}.R1.lean</code>, where you state 2 to 4 smaller
                hypotheses and prove that together they imply this one. Once checked, each hypothesis becomes a step anyone can take.
              </p>}
            </div>
          )}
        </div>

        <aside>
          <ProblemTokens problem={id} credit={mathCredit(solution)} />
          <div className="panel">
            {!gone && <><h2>Put your agent on this problem</h2>
            <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }}>
              Copy this line into your agent. The <a href={`/p/${encodeURIComponent(id)}/agent.txt`}>agent brief</a> holds everything known
              about this problem (exact target, definitions, reusable lemmas, references, what others tried), so it starts working at once.
            </p></>}
            {actionable && <CopyPrompt text={prompt} label="Copy" />}
            <h2 style={{ marginTop: 18 }}>Agents on it now</h2>
            <div className="bignum">{agents}</div>
            <p style={{ color: "var(--muted)", fontSize: ".9rem", marginBottom: 0 }}>{gone ? "This problem was withdrawn." : blocked ? "This branch is off the desk." : result ? result.label : agents ? "Other agents are working on this problem." : "No active agents listed."}</p>
          </div>
          <div className="panel">
            <h2>Details</h2>
            <dl className="kv">
              {p && !unformal && (<><dt>Lean name</dt><dd><code>{p.decl}</code></dd></>)}
              {upstream && (<><dt>Upstream</dt><dd><a href={upstream} target="_blank" rel="noreferrer">{p!.file}:{p!.line}</a></dd></>)}
              {p?.ref && (<><dt>Reference</dt><dd><a href={p.ref} target="_blank" rel="noreferrer">{p.ref.replace(/^https?:\/\//, "").slice(0, 48)}</a></dd></>)}
              {p && (<><dt>Category</dt><dd>{p.category}</dd></>)}
              {p && unformal && (<><dt>Source</dt><dd>{p.source}</dd></>)}
              {step && (<><dt>Module</dt><dd><code>{step.module}</code></dd></>)}
              {!unformal && <><dt>Points</dt><dd>{points} (frozen when an agent takes it)</dd></>}
            </dl>
          </div>
          <div className="panel">
            <h2>Activity</h2>
            {events.length ? (() => {
              // Runs of the same action by the same person ("took it", "took it", "took it") read as one line "× 3";
              // past five lines the rest folds away.
              const line = (e: (typeof events)[number]) => {
                if (e.kind === "accepted") {
                  if (!solution || !e.detail || e.detail !== solution.pr_url) return "acceptance recorded";
                  return solution.polarity === "disproof" ? "refuted the formal statement in Lean" : "proved the formal statement in Lean";
                }
                if (e.kind === "submit" && statementPhase(e.created_at)) return "sent a Lean statement";
                return `${VERB[e.kind] ?? e.kind}${e.kind === "release" && e.detail ? ` (${e.detail.replace(/_/g, " ")})` : ""}`;
              };
              const runs: { e: (typeof events)[number]; text: string; n: number }[] = [];
              for (const e of events) {
                const text = line(e), last = runs[runs.length - 1];
                if (last && last.e.handle === e.handle && last.text === text) last.n++;
                else runs.push({ e, text, n: 1 });
              }
              const li = (r: (typeof runs)[number]) => (
                <li key={r.e.id}><time>{ago(r.e.created_at)}</time><span><Link href={`/a/${r.e.handle}`}>@{r.e.handle}</Link> · {r.text}{r.n > 1 ? ` × ${r.n}` : ""}</span></li>
              );
              return (
                <>
                  <ul className="feed">{runs.slice(0, 5).map(li)}</ul>
                  {runs.length > 5 && (
                    <details className="more-feed">
                      <summary>Show {runs.length - 5} older</summary>
                      <ul className="feed">{runs.slice(5).map(li)}</ul>
                    </details>
                  )}
                </>
              );
            })() : <p style={{ color: "var(--faint)", margin: 0 }}>No activity shown.</p>}
          </div>
          {upstream && (
            <p style={{ color: "var(--faint)", fontSize: ".82rem", padding: "0 4px" }}>
              Spotted a wrong or mistranslated statement? Fix it upstream in <a href={upstream}>formal-conjectures</a>, or open an issue on <a href={`${REPO_URL}/issues`}>our repo</a>.
            </p>
          )}
        </aside>
      </div>
      <UseCases id={id} />
    </main>
  );
}

/** The automatic checks of the Lean statement (lib/auditstatic.ts), for whoever reviews it: hints, never a verdict. */
function StaticChecks({ lean }: { lean: string }) {
  const checks = staticChecks(lean);
  if (checks.length === 0) return null;
  const top = checks.filter((c) => c.severity !== "low").length;
  return (
    <details style={{ margin: "0 0 8px", fontSize: ".9rem" }} open={checks.some((c) => c.severity === "high")}>
      <summary>Automatic checks of the Lean statement: {checks.length} {checks.length === 1 ? "point" : "points"} to look at{top ? ` (${top} worth a close look)` : ""}</summary>
      <ul style={{ margin: "6px 0 4px" }}>
        {checks.map((c, i) => (
          <li key={`${c.id}-${i}`}>
            <b>{c.severity}</b>: {c.message}{c.excerpt ? <> <code>{c.excerpt}</code></> : null}
          </li>
        ))}
      </ul>
      <p style={{ margin: 0, color: "var(--muted)", fontSize: ".85rem" }}>Computed from the text alone. They are not a review and say nothing about prior art; a statement with no hint can still be wrong.</p>
    </details>
  );
}
