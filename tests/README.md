# Tests

| Suite | What | Needs | Run |
|---|---|---|---|
| `test_lint.py` | the submission gate: every file kind and the attacks it must stop | python3 | `python3 -I tests/test_lint.py` |
| `test_oma.sh` | the agent client end to end (next, beat, check, submit, reduce, formalize, release, brief) against a mock desk | bash, python3, git | `bash tests/test_oma.sh` |
| `team.test.mjs` | the team board helpers: Lean snippet rules (same as the gate), PLAN parsing, which teammates' lemmas a merged proof uses (credit), suggestions per role | Node 22.6+ | `node --experimental-strip-types --test tests/team.test.mjs` |
| `cs.e2e.mjs` | the computer-science section off: every address is 404 and holds no title of the list, also with the header `RSC: 1`; on (`CS=1`): pages, notices, list | a running site | `BASE=… node tests/cs.e2e.mjs` |
| `cs.test.mjs` | the computer-science section: every catalogue entry is complete, the home count is the catalogue's, every page and brief says how to take, check and send an answer, who checks it and that a file answer earns no points, no cut link or leftover TeX, every entry point answers 404 without the flag | Node 22.6+ | `node --experimental-strip-types --test tests/cs.test.mjs` |
| `desk-cs.test.mjs`, `mcp-cs.test.mjs` | the desk's `kind=cs` answers (real route, stubbed store) and the MCP tools' section `cs` | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/desk-cs.test.mjs tests/mcp-cs.test.mjs` |
| `test_oma_cs.sh` | the agent client on computer-science problems end to end (next, beat, note, check, submit, release), against the real desk route on stubs | bash, python3, git, Node 22.6+ | `bash tests/test_oma_cs.sh` |
| `test_cs_check.py`, `test_cs_record.py`, `cs-points.test.mjs` | the check of an answer sent as a file (`tools/cs_check.py`), its record (`tools/cs_record.py`), its credit (none for now) | python3, Node 22.6+ | `python3 -I tests/test_cs_check.py` |
| `cs-lean.test.mjs` | computer-science problems answered by a Lean proof as catalogue problems (`scripts/cs_lean_rows.mjs`, `scripts/cs_lean.mjs`, `data/cs_lean.json`): off, only merged work is listed; on, each once and waiting for a statement; a draft is never the statement; a problem taken off the list keeps its files accepted, its page and its credit; no id or title already in the catalogue | Node 22.15+ | `node --experimental-strip-types --test tests/cs-lean.test.mjs` |
| `chemistry.test.mjs`, `desk-chemistry.test.mjs` | the chemistry section: every entry is complete, the script that writes its data (`scripts/chemistry_build.mjs`), its Lean problems as catalogue problems, the desk's `kind=chemistry` answers and the MCP section; a file problem is not handed out before its checking program exists; every entry point answers 404 without the flag | Node 22.15+ | `node --experimental-strip-types --no-warnings --test tests/chemistry.test.mjs tests/desk-chemistry.test.mjs` |
| `chemistry.e2e.mjs` | the chemistry section off (every address is 404 and holds no title of the list) or on (`CHEMISTRY=1`) | a running site | `BASE=… node tests/chemistry.e2e.mjs` |
| `badges.test.mjs` | the contributor page's badge rules (ranks, tiers, open problems per review, pioneer, marathon, polymath, first solver) and chart series | Node 22.6+ | `node --experimental-strip-types --test tests/badges.test.mjs` |
| `profile-handle.test.mjs` | `/a/<handle>` asked in another case than the board's: an empty profile redirects to the board's spelling, a handle known as asked (or with any activity) never does; the ledger keeps the verdict route's problem lookup | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/profile-handle.test.mjs` |
| `ledger-read.test.mjs` | which Workers KV keys a credit ledger refresh reads: only the shards the metas list, the unlisted ones at most every 10 minutes (a shard written but not listed yet is still found); each listed shard is also kept in the data centre's Cache API under its version: a fresh isolate reads the two metas from KV and the shards from the cache, a miss reads KV and stores that shard, a failing cache falls back to KV, no text larger than one shard is held | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/ledger-read.test.mjs` |
| `edgecache-lru.test.mjs` | the isolate's copies of cached JSON values: least recently used out first, two pools bounded by count and size (non-Latin-1 JSON counted twice), large shared values (merged solved list, stats) never pushed out by per-problem keys, ttl and the data centre's max-age unchanged | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/edgecache-lru.test.mjs` |
| `rankings.test.mjs` | the labs and countries rankings (open problems solved only once the statement is checked; steps, warm-ups and mis-stated versions are not problems solved), the GitHub location -> country mapping (cities, US states, ISO codes, flags; unknown -> Not stated), opt-out, and the cached profile lookups against a fake KV and a stubbed GitHub: one KV value, one write per run, at most one run per 10 minutes, a week before a profile is read again, failures retried after an hour, rate limits respected | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/rankings.test.mjs` |
| `verdictcaller.test.mjs` | who may record a credit through `/api/verdict`: only the merging workflows (OIDC) or a maintainer, never an anonymous pull request number | Node 22.6+ | `node --experimental-strip-types --test tests/verdictcaller.test.mjs` |
| `auth.test.mjs` | log in with GitHub, Google, X or LinkedIn (`lib/authcore.ts`): every provider off unless its client id and secret and `SESSION_SECRET` are set; state and PKCE S256 (RFC 7636 vector), the signed flow cookie (state, provider, 10 minutes); the signed session cookie (`__Host-`, HttpOnly, Secure, SameSite=Lax; only its SHA-256 stored); Google's ID token checks; same-origin POSTs; a profile claimed only by a GitHub identity, X and LinkedIn linked only after GitHub; no route takes a typed handle | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/auth.test.mjs` |
| `theme.test.mjs` | light and dark (`lib/theme.ts`, `app/globals.css`): light unless the button was used, the choice kept, a browser that blocks storage, the variant that follows the computer's setting; every colour has a dark value, text at 4.5:1 or more | Node 22.6+ | `node --experimental-strip-types --test tests/theme.test.mjs` |
| `legal.test.mjs` | `/privacy` and `/terms` say what the code does: the length of a login, cookies, scopes, the tables of accounts, what a proposal and a supporter leave, logs, licences; what only the owner can say (`lib/legal.ts`) is left out while unknown, never made up | Node 22.15+ | `node --experimental-strip-types --test tests/legal.test.mjs` |
| `password.test.mjs` | accounts made of an identifier and a password (`lib/passwordcore.ts`): off unless `AUTH_PASSWORDS` is `1`; the scrypt record (own salt, its parameters, older ones replaced); the same work for an unknown identifier; common passwords and listed GitHub handles refused; the keys of the limits on tries; a link finishes only for the login that started it | Node 22.15+ | `node --experimental-strip-types --no-warnings --test tests/password.test.mjs` |
| `points-grandfather.test.mjs` | a problem relabelled a known result or claimed (`lib/points.ts` `was`) keeps its former points for work merged before the change, in the ledger and in the verdict route, which scores every credit at its merge time (`pointsAtMerge`), not when the credit call arrives; every `"from"` in the data parses | Node 22.6+ | `node --experimental-strip-types --no-warnings --test tests/points-grandfather.test.mjs` |
| `test_points_never_lower.sh` | `supabase/migrations/033_points_never_lower.sql` applied twice on a scratch database (001-004 first), then `tests/points_never_lower.sql`: a verdict sent again never lowers the recorded points, a higher figure raises them, a withdrawal (`rejected`) still works | PostgreSQL 13+ (`psql`, `createdb`) | `bash tests/test_points_never_lower.sh` |
| `test_auth_sql.sh` | `supabase/migrations/030_social_login.sql` applied twice on a scratch database, then every rule through `oma_api` (`tests/auth_sql_test.sql`): sign in, link, move, refusals, unlink, logout, expiry, handle takeover | PostgreSQL 13+ (`psql`, `createdb`) | `bash tests/test_auth_sql.sh` |
| `mail.test.mjs` | the emails of accounts (`lib/mailcore.ts`) with a fake sender: off unless switched on, one plain address, a confirmation or reset token only after the "#" of its link (never in an address a server is asked for), nothing in the log, the address in use told before any change, no tracking, no number of points, one-click unsubscribe, the queue's query by its index | Node 22.13+ (`node:sqlite`) | `node --experimental-strip-types --no-warnings --test tests/mail.test.mjs` |
| `account-work.test.mjs` | a signed-in person's own page and file (`app/account/work`, `app/account/export`): off unless `ACCOUNT_WORK` is `1`; only the session's linked GitHub name, confirmed by GitHub in the last 24 hours (by the Worker itself when the login is older: one question for many visits at once, 5 an hour per account, none for 5 minutes after a 403 or 429), decides whose data is read; its desk read never opens the desk's breaker; no cell of the file runs as a formula; the wait as a range and when none is given; the list of proofs with their state; desk sessions without their id; the D1 queries on SQLite, by their indexes; a source that is down is named | Node 22.6+ (`node:sqlite`) | `node --experimental-strip-types --no-warnings --test tests/account-work.test.mjs` |
| `test_mail_sql.sh` | `supabase/migrations/041_account_mail.sql` applied twice on a scratch database (002, 030 and 038 first), then `tests/mail-sql.mjs`: an address touched only with the password or a GitHub or Google sign-in under 15 minutes old, the address in use told first; a way to log in added or removed only after the same proof, refused by the table itself, and told to the address in use, the last login that can prove who is there kept, changes of one account at the same moment; a GitHub name kept by the user id that first came with it; the day's shares, the limits per place asked from and for new accounts; an address masked for a session of X or LinkedIn; a new password stops a pending change, links used once, the limits, once per proof with runs at once or stopped half way, grouping, unsubscribe | PostgreSQL 13+ (`psql`, `createdb`), Node 22.6+ | `bash tests/test_mail_sql.sh` |
| `test_work_sql.sh` | `042_account_work.sql` after every migration before it, twice: when GitHub last confirmed a name, and a name's desk sessions (each state, every spelling, nobody else's, no session id), all through `oma_api` | PostgreSQL 13+ (`psql`, `createdb`) | `bash tests/test_work_sql.sh` |
| `test_account_migrations.sh` | 030, 038, 041 and 042 in that order, twice, after every other migration of the repository on an empty database with a row in its tables: nothing that existed before is different (columns, constraints, indexes, triggers, rights, rows, functions), `oma_api` only gains lines, the eleven new tables are out of reach without the secret | PostgreSQL 13+ (`psql`, `createdb`) | `bash tests/test_account_migrations.sh` |
| `test_password_sql.sh` | `supabase/migrations/038_password_login.sql` after 030, applied twice on a scratch database with Supabase's default grants: nothing reachable without the secret, the rules of 030 unchanged, then every rule of 038 through `oma_api` (`tests/password_sql_test.sql`) | PostgreSQL 13+ (`psql`, `createdb`) | `bash tests/test_password_sql.sh` |
| `auth.e2e.mjs` | without the login settings: no Log in link, `/login`, `/account`, `/api/auth/*` and the routes of the emails are 404, profiles unchanged | a running site | `BASE=… node tests/auth.e2e.mjs` |
| `password.e2e.mjs` | with passwords on: making an account, signing in, same answer and time for an unknown identifier, limits that cannot lock the owner out, linking GitHub only with the password, other browsers logged out by a new password or by "Log out everywhere", oversized forms, forms from other sites, cookies, caching | a local copy with `AUTH_PASSWORDS=1`, a `SESSION_SECRET` and a scratch database (002, 030, 038, 041) | `BASE=http://localhost:3961 node tests/password.e2e.mjs` |
| `d1sync.test.mjs` | the incremental D1 catalogue import: statement parsing, row diff, fallbacks to a full import, a run stopped after any statement finished by the next, same rows and search results (bm25) as a full import | Node 22.13+ (`node:sqlite`) | `node --no-warnings --test tests/d1sync.test.mjs` |
| `api.test.mjs` | the site against a live desk: search, desk life cycle and limits, verdicts, credits, reductions, pages, briefs | a running site wired to Supabase, `OMA_VERDICT_SECRET`, `tests/fixtures.sql` loaded | `BASE=… OMA_VERDICT_SECRET=… TEST_REDUCTION_PARENT=Erdos3.erdos_3.variants.green_tao node --test tests/api.test.mjs`, then `tests/cleanup.sql` |
| `e2e.mjs` | every page in a browser, desktop and phone: no JS error, no failed request, no horizontal scroll; search, tabs, paging, menus, copy, map | Playwright | `BASE=… node tests/e2e.mjs` |
| `sweep.mjs` | the page and the agent brief of every problem return 200 | a running site | `BASE=… node tests/sweep.mjs [sample]` |
| Lean checker | real compilation in GitHub Actions: accept, reject, axiom, statement, reduction, step, proof of a statement formalized here | branch `sandbox/checker-test` | push to that branch |

CI (`.github/workflows/test.yml`) runs lint, client, type check, build, browser and a 2,000-problem sweep on every push.

### Contribution certificates

Use Node 22.23.0 or a later 22.x release and install the locked dependencies
and Playwright Chromium. Make a disposable copy of the web tree without
`.git`, `.dev.vars*`, `.env*`, generated files, or the proof and reduction
trees. Run the fixture commands in that copy. It is fine to omit the
statement corpus from the fixture copy. The fixture generates a local key,
replaces the catalog and reviews with test cases, and points the Worker at a
read-only RPC stub on port 3124. Keep the copy and its key out of Git.

In one terminal, run the stub throughout the signing phases.

    node tests/certificate-fixture.mjs serve

In the disposable copy, prepare the first snapshot and build the preview.

    node tests/certificate-fixture.mjs prepare initial
    npm run build:vinext
    CLOUDFLARE_VITE_FORCE_LOCAL=true npx vite preview --host 127.0.0.1 --port 3123 --strictPort

Once the preview is up, seed the local D1 database and run the initial phase.
Use the same absolute `CERT_ARTIFACTS` scratch directory throughout.

    node scripts/seed_d1.mjs --local http://127.0.0.1:3123
    node scripts/seed_d1.mjs --local http://127.0.0.1:3123 --part mo
    node --test --test-name-pattern='^initial:' tests/certificate.test.mjs

To reproduce the original bug, use the original application code with the same
fixture. Run `^initial: pending` with `CERT_CAPTURE_BASELINE=1`. Both assertions
should fail for the obsolete novelty claim. The JSON check saves the actual
old file before asserting the claim. On the fixed build, leave the variable
unset. When replaying without the old build, the initial phase generates an
equivalent archive using the disposable key.

Stop preview, run `node tests/certificate-fixture.mjs prepare transition`, and
repeat the build, startup and seeding commands. Use
`--test-name-pattern='^transition:'` to check review transitions and uncached
certificate documents and link navigation. Stop the preview and start the same
build with `.dev.vars` moved away and the Desk and signing variables absent
from the environment. Run `--test-name-pattern='^offline:'` to verify the saved
files without signing or Desk access.

For the Vinext cache control, use the transition snapshot and its key. In the
disposable copy, restore `revalidate = 600` and add
`export function generateStaticParams() { return []; }` to the certificate page.
The pinned Vinext release requires this opt-in before a dynamic route can use
its page cache. Rebuild, restart and run `--test-name-pattern='^control:'` to
exercise the cache boundary. Keep the probe out of the production route.
Run `node --test tests/certificate-cache.test.mjs` in the source checkout to
check the separate Worker page cache boundary with old entries for people and
crawlers.
