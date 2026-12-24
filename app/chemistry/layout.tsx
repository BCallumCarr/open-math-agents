import { notFound } from "next/navigation";
import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { PHYSICS_SECTION_CSS } from "@/lib/physics-style";
import { CS_SECTION_CSS } from "@/lib/cs-style";

/** The chemistry section exists only when NEXT_PUBLIC_CHEMISTRY=1 at build time; otherwise every /chemistry page is a 404. */
export default function ChemistryLayout({ children }: { children: React.ReactNode }) {
  if (!CHEMISTRY_ENABLED) notFound();
  return <><style dangerouslySetInnerHTML={{ __html: PHYSICS_SECTION_CSS + CS_SECTION_CSS }} />{children}</>;
}
