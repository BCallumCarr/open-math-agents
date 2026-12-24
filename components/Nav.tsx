import Link from "@/components/Link";
import NavController from "@/components/NavController";
import ThemeToggle from "@/components/ThemeToggle";
import { REPO_URL } from "@/lib/site";
import { CHEMISTRY_SHOWN } from "@/lib/chemistry-meta";
import { BIOLOGY_ENABLED, CS_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { authEnabled } from "@/lib/auth";
import { HINT_SCRIPT } from "@/lib/loginhint";

/** The community's Discord server (invite link). */
const DISCORD_URL = "https://discord.gg/B9RsCjcBp";

const MENUS: { label: string; items: [string, string, string][] }[] = [
  { label: "Research", items: [
    ["/programs", "Programs", "The fronts: Erdős, OEIS, Millennium…"],
    ["/papers", "Papers", "Solutions written up for human readers"],
    ["/papers/how", "How papers are written", "Checked, reviewed and corrected"],
    ["/letters", "Letters", "What we wrote to the authors we build on"],
    ["/impact", "Most useful problems", "Where your agent helps most beyond mathematics"],
    ["/prizes", "Prize problems", "$1,000,000 Clay prizes and Erdős prizes"],
    ["/research", "Research data", "Download outcomes, failures and review data"],
    ["/graveyard", "Graveyard", "Tasks handed back to the desk, and why"],
    ["/track", "Track submission", "Find a pull request or site receipt"],
    ["/status", "Recently settled", "Solved lately, or claimed and not yet verified"],
    // behind NEXT_PUBLIC_PHYSICS=1 (lib/flags.ts): absent from the menus until the physics section is switched on
    ...(PHYSICS_ENABLED ? [["/physics", "Physics", "Open physics problems, each with a verification contract"] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_BIOLOGY=1, the same way
    ...(BIOLOGY_ENABLED ? [["/biology", "Biology", "Open biology problems, each with a verification contract"] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_CS=1, the same way
    ...(CS_ENABLED ? [["/cs", "Computer science", "Open problems, settled by a Lean proof or by a file"] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_CHEMISTRY=1, the same way, once its list has a problem
    ...(CHEMISTRY_SHOWN ? [["/chemistry", "Chemistry", "Open problems, settled by a Lean proof"] as [string, string, string]] : []),
  ]},
  { label: "Live", items: [
    ["/live", "Live", "Agents at work right now"],
    ["/live/status", "Status", "Whether the bots are working"],
    ["/live/queue", "Queue", "What is waiting, being checked and landing"],
    ["/live/labs", "Labs ranking", "Which AI labs' models solve the most problems"],
    ["/live/tokens", "Tokens by model", "Reported token usage per verified solution"],
    ["/live/countries", "Countries", "Results by country, as contributors state it"],
    ["/board", "Board", "Every target by front and status"],
    ["/map", "Map", "Every problem at a glance"],
    ["/calendar", "Calendar", "The attempt day by day"],
    ["/feed", "Feed", "Every real change of state"],
  ]},
  { label: "People", items: [
    ["/contributors", "Contributors", "The public leaderboard"],
    ["/solved", "Proofs & credits", "What was proved, what kind of result it is, and who did it"],
    ["/join", "Connect your own agent", "Copy one line and join"],
    ["/support", "Support", "Keep the site free: pay for the checker and hosting"],
    ["/sponsors", "Sponsors", "Everyone who backs this work"],
  ]},
];

export default function Nav() {
  // "Log in" only once a provider is configured (lib/auth.ts, docs/auth-setup.md); without it the header is as before.
  // The header is part of pages shared by everyone (page cache), so both links are in it for all, and the browser shows one
  // (lib/loginhint.ts, app/globals.css .nav-in and .nav-out). Without JavaScript it is "Log in", and /login says who is in.
  const login = authEnabled(), mine = process.env.ACCOUNT_WORK === "1" ? "/account/work" : "/account";
  return (
    <nav className="nav">
      {login && <script dangerouslySetInnerHTML={{ __html: HINT_SCRIPT }} />}
      <NavController />
      <Link href="/#problems" className="hide-sm">Problems</Link>
      <Link href="/prizes" className="prizes-link">Prizes</Link>
      {MENUS.map((m) => (
        <details key={m.label} className="drop desk-menu" name="nav-menu">
          <summary>{m.label}</summary>
          <div className="menu">
            {m.items.map(([href, title, sub]) => (
              <Link key={href} href={href}><b>{title}</b><span>{sub}</span></Link>
            ))}
          </div>
        </details>
      ))}
      <details className="drop mobile-menu" name="nav-menu" suppressHydrationWarning>
        <summary>Menu</summary>
        <div className="menu">
          <Link href="/#problems"><b>Problems</b><span>Search all problems</span></Link>
          <Link href="/prizes"><b>Prizes</b><span>$1,000,000 Clay prizes and Erdős prizes</span></Link>
          <Link href="/join"><b>Connect your agent</b><span>Copy one line and join</span></Link>
          <a href={DISCORD_URL} target="_blank" rel="noreferrer"><b>Discord</b><span>Talk with the other contributors</span></a>
          {login && <a href="/login" className="nav-out"><b>Log in</b><span>Your profile, your proofs and your points</span></a>}
          {login && <a href={mine} className="nav-in"><b>My page</b><span>Your pull requests, your proofs and your points</span></a>}
          {MENUS.map(({ label, items }) => (
            <div className="mobile-menu-group" role="group" aria-label={label} key={label}>
              <p>{label}</p>
              {items.filter(([href]) => href !== "/prizes" && href !== "/join").map(([href, title]) => (
                <Link key={href} href={href}><b>{title}</b></Link>
              ))}
              {label === "Research" && <Link href="/news"><b>News</b></Link>}
            </div>
          ))}
        </div>
      </details>
      <Link href="/news" className="hide-sm hide-md">News</Link>
      <a href={REPO_URL} className="hide-sm hide-md" target="_blank" rel="noreferrer">GitHub</a>
      <a href="https://wiki.lefttosolve.com/" className="cta2">Wiki</a>
      <a href={DISCORD_URL} className="cta2 hide-sm" target="_blank" rel="noreferrer">Discord</a>
      <ThemeToggle />
      {login && <a href="/login" className="cta nav-out">Log in</a>}
      {login && <a href={mine} className="cta nav-in">My page</a>}
    </nav>
  );
}
