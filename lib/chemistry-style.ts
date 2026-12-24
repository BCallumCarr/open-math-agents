/** The chemistry card of the home page (components/HomeDomains.tsx), shipped only while the section is on
 * (NEXT_PUBLIC_CHEMISTRY=1), after the computer-science card's rules, never in app/globals.css. The card is that card: same
 * classes, no new colour. Five cards: three then two on a desktop, two by two with the last one across on a tablet, one
 * above the other on a phone. The /chemistry pages have no rule of their own (CS_SECTION_CSS). */
export const HOME_DOMAINS_CHEM_CSS = `
.domain.chem:hover{border-color:var(--accent);background:var(--accent-tint)}
.domains.domains-5{grid-template-columns:repeat(6,minmax(0,1fr))}
.domains-5 .domain{grid-column:span 2}.domains-5 .domain:nth-child(n+4){grid-column:span 3}
@media (max-width:1040px){.domains.domains-5{grid-template-columns:repeat(2,minmax(0,1fr))}.domains-5 .domain,.domains-5 .domain:nth-child(n+4){grid-column:auto}.domains-5 .domain:nth-child(5){grid-column:1/-1}}
@media (max-width:720px){.domains.domains-5{grid-template-columns:minmax(0,1fr)}.domains-5 .domain:nth-child(5){grid-column:auto}}`;
