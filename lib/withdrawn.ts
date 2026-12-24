import { chemProblem, chemProblems } from "@/lib/chemistry";
import { csProblem, csProblems } from "@/lib/cs";
import { CHEMISTRY_ENABLED, CS_ENABLED } from "@/lib/flags";
import { STEP_RE } from "@/lib/steps";

let some: boolean | undefined;
/** Whether any problem of the two lists is withdrawn (they come with the build: looked up once). */
const any = () => (some ??= (CS_ENABLED && csProblems().some((p) => p.withdrawn)) || (CHEMISTRY_ENABLED && chemProblems().some((p) => p.withdrawn)));

/** A problem the computer-science or chemistry list has withdrawn, or a step of one (`parent`.R<n>.H<k>). A Lean problem of those
 * lists is a mathematics catalogue problem too: the desk refuses it on every path (named, by kind, force=1) and its page invites no work. */
export function withdrawnFrom(id: string): { id: string; why: string; list: string } | null {
  if (!any()) return null;
  let own = id;
  for (let m = STEP_RE.exec(own); m; m = STEP_RE.exec(own)) own = m[1];   // (a step of a step too)
  const cs = CS_ENABLED ? csProblem(own) : null, chem = CHEMISTRY_ENABLED ? chemProblem(own) : null;
  return cs?.withdrawn ? { id: own, why: cs.withdrawn, list: "cs" } : chem?.withdrawn ? { id: own, why: chem.withdrawn, list: "chemistry" } : null;
}
