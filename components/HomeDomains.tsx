import Link from "@/components/Link";
import { HOME_DOMAINS_CSS } from "@/lib/physics-style";
import { HOME_DOMAINS_BIO_CSS } from "@/lib/biology-style";
import { HOME_DOMAINS_CS_CSS } from "@/lib/cs-style";
import { HOME_DOMAINS_CHEM_CSS } from "@/lib/chemistry-style";

const fmt = (n: number) => n.toLocaleString("en-US");

/** Home page, design D (rendered only with NEXT_PUBLIC_PHYSICS=1): the visitor picks a domain. Mathematics shows the
 * open problems left; physics the open problems of its curated catalogue (content/physics/problems). With none yet,
 * the physics card says the section is opening instead of showing a 0. With NEXT_PUBLIC_BIOLOGY=1 too (biologyOpen
 * given), a third card, biology (content/biology/problems), the same way; without it the cards render as before.
 * With NEXT_PUBLIC_CS=1 (csOpen given), a fourth card, computer science (content/cs). With
 * NEXT_PUBLIC_CHEMISTRY=1 (chemOpen given), one more, chemistry (content/chemistry). */
export default function HomeDomains({ mathOpen, physicsOpen, biologyOpen, csOpen, chemOpen }: { mathOpen: number; physicsOpen: number; biologyOpen?: number; csOpen?: number; chemOpen?: number }) {
  const bio = biologyOpen !== undefined;
  const cs = csOpen !== undefined;
  const chem = chemOpen !== undefined;
  return (
    <>
      <style dangerouslySetInnerHTML={{ __html: (bio ? HOME_DOMAINS_CSS + HOME_DOMAINS_BIO_CSS : HOME_DOMAINS_CSS) + (cs || chem ? HOME_DOMAINS_CS_CSS : "") + (chem ? HOME_DOMAINS_CHEM_CSS : "") }} />
      <div className={(bio ? "domains domains-3" : "domains") + (cs || chem ? " domains-4" : "") + (cs && chem ? " domains-5" : "")}>
        <Link className="domain math" href="/#problems">
          <span className="k">Mathematics</span>
          <span className="n">{fmt(mathOpen)}</span>
          <p>Open problems from Erdős to the Millennium Prize, stated in Lean 4. A proof checker decides.</p>
          <span className="go">Browse problems ↓</span>
        </Link>
        <Link className="domain phys" href="/physics">
          <span className="k">Physics</span>
          {physicsOpen > 0 ? (
            <>
              <span className="n">{fmt(physicsOpen)}</span>
              <p>Open problems with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          ) : (
            <>
              <span className="n soon">Opening soon</span>
              <p>The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          )}
          <span className="go">Open the physics section →</span>
        </Link>
        {bio ? (
          <Link className="domain bio" href="/biology">
            <span className="k">Biology · New</span>
            {biologyOpen > 0 ? (
              <>
                <span className="n">{fmt(biologyOpen)}</span>
                <p>Open problems with a verification contract: a Lean proof or a certified computation, checked online.</p>
              </>
            ) : (
              <>
                <span className="n soon">Opening soon</span>
                <p>The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.</p>
              </>
            )}
            <span className="go">Open the biology section →</span>
          </Link>
        ) : null}
        {cs ? (
          <Link className="domain cs" href="/cs">
            <span className="k">Computer science</span>
            <span className={csOpen > 0 ? "n" : "n soon"}>{csOpen > 0 ? fmt(csOpen) : "Opening soon"}</span>
            <p>Open problems from sorting networks to complexity, each settled by a Lean proof or by a file.</p>
            <span className="go">Open the section →</span>
          </Link>
        ) : null}
        {chem ? (
          <Link className="domain chem" href="/chemistry">
            <span className="k">Chemistry</span>
            <span className={chemOpen > 0 ? "n" : "n soon"}>{chemOpen > 0 ? fmt(chemOpen) : "Opening soon"}</span>
            <p>Open problems about molecules, crystals and reactions, settled by a Lean proof. Some open once their checker is ready.</p>
            <span className="go">Open the section →</span>
          </Link>
        ) : null}
      </div>
    </>
  );
}
