import meta from "@/content/chemistry/meta.json";
import { CHEMISTRY_ENABLED } from "@/lib/flags";

/** The chemistry section's numbers for the menu and the home page (content/chemistry/meta.json), which do not load its list.
 * total: every problem listed; open: those not withdrawn; lean: the open ones settled by a Lean proof. */
const M = meta as { total: number; open: number; lean: string[] };
/** Shown in the menu and on the home page: switched on, and with a list (without one /chemistry is a 404). */
export const CHEMISTRY_SHOWN = CHEMISTRY_ENABLED && M.total > 0;
/** The open problems left: without those whose Lean proof was accepted. */
export const chemOpenLeft = (isSolved: (id: string) => boolean): number => M.open - M.lean.filter(isSolved).length;
