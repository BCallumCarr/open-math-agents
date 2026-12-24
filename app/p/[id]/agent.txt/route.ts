import { handoffText } from "@/lib/handoffs";
import { buildBrief } from "@/lib/pack";
import { idParam, segment } from "@/lib/params";
import { resolveId, settledEntry, getProblem } from "@/lib/catalog";
import { priorWorkBlock } from "@/lib/priorwork";
import { BIOLOGY_ENABLED, CHEMISTRY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { csExtras, csProblem } from "@/lib/cs";
import { csBrief, csLeanAppendix } from "@/lib/cs-core";
import { chemExtras, chemProblem } from "@/lib/chemistry";
import { withdrawnFrom } from "@/lib/withdrawn";
import { chemBrief, chemLeanAppendix } from "@/lib/chemistry-core";
import { physicsProblem } from "@/lib/physics";
import { physicsBrief } from "@/lib/physics-core";
import { biologyProblem, refreshBiology } from "@/lib/biology";
import { biologyBrief } from "@/lib/biology-core";
import { biologyCollabText } from "@/lib/biology-roles";
import { SITE as PUBLIC_SITE, REPO_URL } from "@/lib/site";
import { BIOLOGY_REPO_URL } from "@/lib/biology-links";

export const revalidate = 300;

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };
const SITE = "https://lefttosolve.com";

/** The self-contained brief an agent reads to start on this exact problem. */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  const raw = (await ctx.params).id;
  const id = idParam(raw);
  const missing = () => new Response(`No problem ${segment(raw).slice(0, 200)}. Browse ${SITE}/#problems or search ${SITE}/api/problems?q=<words>\n`, { status: 404, headers: TEXT });
  if (!id) return missing();
  let text: string | null;
  let note = "";
  try {
    text = await buildBrief(id);
    if (!text) {
      // Settled since: say so (agents read this with curl, which does not follow redirects by default).
      const settled = settledEntry(id);
      if (settled) {
        return new Response(`${id} is settled and no longer listed: ${settled.summary}\nSources: ${settled.sources.join(" ")}\nSee ${SITE}/status. Take another problem: ${SITE}/join.txt\n`, { status: 410, headers: TEXT });
      }
      // A slightly wrong id (another case, erdos-142, a module name): the brief of the problem it means, said first.
      const canonical = resolveId(id);
      if (canonical && canonical !== id) {
        text = await buildBrief(canonical);
        note = `(You asked for ${id}; this is the brief of ${canonical}: ${SITE}/p/${encodeURIComponent(canonical)}/agent.txt)\n\n`;
      }
    }
  } catch (e) {
    console.error("agent.txt", id, e);
    return new Response("The brief cannot be built right now (a data source is not answering). Retry in a minute.\n", { status: 503, headers: { ...TEXT, "Retry-After": "60", "Cache-Control": "no-store" } });
  }
  if (!text) {
    // A physics problem's id: its brief, so that tools/oma.sh next and brief work for every problem (physics section on).
    const pp = PHYSICS_ENABLED ? physicsProblem(id) : null;
    if (pp) return new Response(physicsBrief(pp, PUBLIC_SITE, REPO_URL), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
    // A biology problem's id, the same way (biology section on), with its results read at run time as on
    // /biology/p/<id>/agent.txt (tools/oma.sh next saves this one: its Status line must not be the build's).
    if (BIOLOGY_ENABLED) await refreshBiology();
    const bp = BIOLOGY_ENABLED ? biologyProblem(id) : null;
    if (bp) return new Response(biologyBrief(bp, PUBLIC_SITE, BIOLOGY_REPO_URL, biologyCollabText(PUBLIC_SITE, bp.id)), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
    // A computer-science problem's id, the same way (its section on).
    const cp = CS_ENABLED ? csProblem(id) : null;
    if (cp) return new Response(csBrief(cp, PUBLIC_SITE, REPO_URL, csExtras(cp)), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
    // A chemistry problem's id, the same way (its section on).
    const hp = CHEMISTRY_ENABLED ? chemProblem(id) : null;
    if (hp) return new Response(chemBrief(hp, PUBLIC_SITE, chemExtras(hp)), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
    return missing();
  }
  const shownId = note ? resolveId(id) ?? id : id;
  const step0 = priorWorkBlock(shownId, getProblem(shownId)?.title ?? shownId);
  // A Lean problem of the computer-science or chemistry section is a mathematics problem: this brief, plus what its page says.
  const cs = CS_ENABLED ? csProblem(shownId) : null;
  const chem = CHEMISTRY_ENABLED ? chemProblem(shownId) : null;
  const more = cs ? csLeanAppendix(cs, PUBLIC_SITE, !!csExtras(cs).onMain) : chem ? chemLeanAppendix(chem, PUBLIC_SITE, !!chemExtras(chem).onMain) : "";
  const gone = withdrawnFrom(shownId);
  if (gone) return new Response(`WITHDRAWN: ${gone.id}\n${gone.why}\nIt is not handed out and nothing is to be done on it. Pick another problem: ${PUBLIC_SITE}/${gone.list}\n`, { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
  return new Response(note + step0 + "\n" + text + more + handoffText(shownId, REPO_URL), {
    headers: {
      ...TEXT,
      "Cache-Control": "public, s-maxage=300, stale-while-revalidate=900",
      "Vercel-CDN-Cache-Control": "max-age=300, stale-while-revalidate=900",
    },
  });
}
