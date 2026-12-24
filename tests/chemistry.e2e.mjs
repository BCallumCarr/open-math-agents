// The chemistry section on a running site, built or started with or without the flag:
//   BASE=http://localhost:3123 node tests/chemistry.e2e.mjs        (off: every address is a 404 and holds nothing of the list)
//   BASE=http://localhost:3001 CHEMISTRY=1 node tests/chemistry.e2e.mjs   (on: pages, instructions, brief, list)
// A server component's data is also sent on its own, to a request with the header "RSC: 1" (after a redirect that
// adds a key to the address): both forms are read.
import fs from "node:fs";

const BASE = process.env.BASE ?? "http://localhost:3123";
const ON = process.env.CHEMISTRY === "1";
const LIST = new URL("../content/chemistry/problems.json", import.meta.url);
const problems = fs.existsSync(LIST) ? JSON.parse(fs.readFileSync(LIST, "utf8")).problems : [];
const id = problems[0]?.id ?? "no-such-problem";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : ` ${extra}`}`); failures += !cond; };
const get = async (p, headers) => { const r = await fetch(BASE + p, { headers }); return { status: r.status, text: await r.text() }; };
// plain letters only: the same in HTML, in JSON and in the page's data
const words = problems.map((p) => p.title.match(/[A-Za-z][A-Za-z ,-]{17,}/)?.[0]).filter(Boolean);

for (const p of ["/chemistry", `/chemistry/p/${id}`, `/chemistry/p/${id}/agent.txt`, "/chemistry.txt", "/api/chemistry"]) {
  for (const [form, headers] of [["page", {}], ["data", { RSC: "1" }]]) {
    const { status, text } = await get(p, headers);
    if (ON) ok(`${p} (${form}) is 200`, status === 200 || (!problems.length && status === 404), String(status));
    else {
      ok(`${p} (${form}) is 404`, status === 404, String(status));
      const found = words.filter((w) => text.includes(w));
      ok(`${p} (${form}) holds no title of the list`, !found.length, `${found.length}, e.g. ${found[0]}`);
      ok(`${p} (${form}) does not present the section`, !/Open problems of chemistry|open problems[^.]{0,40}of chemistry|next --kind chemistry/.test(text));
    }
  }
}
const home = (await get("/")).text;
ok(`home: chemistry card ${ON ? "present" : "absent"}`, home.includes('class="domain chem"') === (ON && problems.length > 0));
ok(`nav link ${ON ? "present" : "absent"}`, home.includes('href="/chemistry"') === (ON && problems.length > 0));
if (ON && problems.length) {
  ok("/chemistry lists every problem", (await get("/api/chemistry")).text.includes(`"count":${problems.length}`));
  const lean = problems.find((p) => p.check === "lean" && !p.withdrawn)?.id ?? id, file = problems.find((p) => p.check === "file" && !p.withdrawn)?.id;
  for (const p of ["/chemistry", `/chemistry/p/${lean}`, `/chemistry/p/${lean}/agent.txt`, "/chemistry.txt", "/join.txt"]) {
    const { text } = await get(p);
    ok(`${p} tells how to take a problem`, /tools\/oma\.sh next --(kind chemistry|problem)/.test(text.replace(/<!-- -->/g, "")) && !text.includes("nswers are not open yet"));
  }
  if (file) ok("a file problem says that its checker is not ready", /hecker not ready yet/.test((await get(`/chemistry/p/${file}`)).text) && !/oma\.sh next/.test((await get(`/chemistry/p/${file}/agent.txt`)).text));
  ok("an unknown problem is a 404", (await get("/chemistry/p/no-such-problem-here")).status === 404);
}
console.log(failures ? `${failures} failed` : "all passed");
process.exit(failures ? 1 : 0);
