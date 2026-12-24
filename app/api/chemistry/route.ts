import { NextResponse } from "next/server";
import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { chemExisting, chemExtras, chemProblems, chemStatus } from "@/lib/chemistry";
import { chemProved } from "@/lib/chemistry-proved";
import { POINTS, existingPath, leanState, takeable } from "@/lib/chemistry-core";
import { SITE } from "@/lib/site";

/** The chemistry catalogue as JSON, one short entry per problem with how to take it; the brief holds the rest.
 * 404 while the section is off. */
export async function GET() {
  if (!CHEMISTRY_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const proved = await chemProved();
  const problems = chemProblems().map((p) => {
    const x = chemExtras(p, proved);
    const status = chemStatus(p, proved);
    return {
      id: p.id, title: p.title, status, field: p.field, check: p.check, difficulty: p.difficulty,
      // who checks the answer: Lean, or nobody yet (a file problem whose checking program is still to be written)
      checked_by: p.check === "lean" ? "lean" : null, lean_statement: leanState(p, x.onMain), known: p.known,
      ...(x.results?.length ? { accepted: x.results.map((r) => ({ by: r.by, pr: r.pr, date: r.date })) } : {}),
      ...(x.proved ? { proof: `${SITE}/p/${encodeURIComponent(p.id)}` } : {}),
      // null: not handed out (withdrawn, solved, no checking program yet, or not on the mathematics desk)
      take: takeable(p, x, status) ? `tools/oma.sh next --problem ${p.id}` : null,
      check_with: p.check === "lean" ? `tools/oma.sh check ${p.id}` : null,
      url: `${SITE}/chemistry/p/${p.id}`, brief: `${SITE}/chemistry/p/${p.id}/agent.txt`,
    };
  });
  return NextResponse.json(
    { answers_open: true, count: problems.length, points: POINTS, take: "tools/oma.sh next --kind chemistry [--field <part of a field's name>]", guide: `${SITE}/chemistry.txt`, join: `${SITE}/join.txt`, problems,
      // chemistry questions of the site's other catalogues, taken there
      elsewhere: chemExisting(proved).map((p) => ({ id: p.id, title: p.title, take: p.section ? null : `tools/oma.sh next --problem ${p.id}`, url: `${SITE}${existingPath(p)}` })) },
    { headers: { "Cache-Control": "public, max-age=300", "Access-Control-Allow-Origin": "*" } },
  );
}
