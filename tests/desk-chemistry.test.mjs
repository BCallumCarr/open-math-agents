// The desk's chemistry handouts (app/api/desk/next kind=chemistry) and section "chemistry" of the MCP tools, over the small list of
// tests/cs_desk_stub.mjs: Lean problems go out as mathematics, a file problem does not go out (no checking program yet), and
// nothing changes with the section off. Run: node --test tests/desk-chemistry.test.mjs
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import test from "node:test";

process.env.CHEMISTRY_ON = "1";
const { GET, state } = await import("./cs_desk_stub.mjs");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};
const drawn = async (q, n = 40) => { const s = new Set(); for (let i = 0; i < n; i++) s.add((await ask(q)).body.problem.id); return [...s].sort(); };

test("kind=chemistry hands out the open Lean problems of the mathematics catalogue, and only those", async () => {
  assert.deepEqual(await drawn("kind=chemistry", 80), ["example-chem-lean", "example-chem-ready"]);
  assert.deepEqual(await drawn("kind=chemistry&check=lean"), ["example-chem-lean", "example-chem-ready"]);
  assert.deepEqual(await drawn("kind=chemistry&field=crystal"), ["example-chem-ready"]);
  assert.equal((await ask("kind=chemistry&check=other")).body.error, "bad_check");
  assert.equal((await ask("kind=chemistry&field=nothing-like-it")).body.error, "nothing_matches");
});
test("they are handed out as mathematics: first the statement, then the proof", async () => {
  const s = (await ask("problem=example-chem-lean")).body;
  assert.equal(s.task, "formalize");
  assert.equal(s.file, "statements/example-chem-lean.lean");
  assert.equal((await ask("problem=example-chem-ready")).body.file, "proofs/example-chem-ready.lean");
  assert.equal((await ask("kind=chemistry&field=graph")).body.file, "statements/example-chem-lean.lean");
});
test("a file problem is not handed out, and the answer says why; no lease is taken", async () => {
  state.taken.length = 0;
  for (const q of ["problem=example-chem-file", "problem=example-chem-file&force=1"]) {
    const r = await ask(q);
    assert.deepEqual([r.status, r.body.error], [409, "not_available"], q);
    assert.match(r.body.hint, /program is still to be written/);
  }
  const r = await ask("kind=chemistry&check=file");
  assert.deepEqual([r.status, r.body.error], [404, "nothing_matches"]);
  assert.deepEqual(state.taken, []);
});
test("the least crowded first; solved, proved on main or reported ones are skipped", async () => {
  state.crowd = { "example-chem-lean": 2 };
  assert.deepEqual(await drawn("kind=chemistry"), ["example-chem-ready"]);
  state.crowd = {};
  state.solved = ["example-chem-ready"];
  assert.deepEqual(await drawn("kind=chemistry"), ["example-chem-lean"]);
  assert.equal((await ask("problem=example-chem-ready")).body.error, "already_solved");
  state.solved = [];
  state.elsewhere = { "example-chem-ready": { url: "https://example.org/paper", at: "2026-12-01T00:00:00Z" } };
  assert.deepEqual(await drawn("kind=chemistry"), ["example-chem-lean"]);
  assert.equal((await ask("problem=example-chem-ready")).body.error, "reported_solved_elsewhere");
  state.elsewhere = {};
});
test("by name: not on the mathematics desk, unknown", async () => {
  assert.equal((await ask("problem=example-chem-unlisted")).body.error, "not_available");
  assert.equal((await ask("kind=chemistry&problem=example-chem-nothing")).status, 404);
  assert.equal((await ask("kind=chemistry&problem=example-chem-gone")).body.error, "withdrawn");
});
test("a withdrawn problem is not handed out on any path, its statement merged or not, nor the steps of its reductions", async () => {
  state.taken.length = 0;
  for (const [id, year] of [["example-chem-gone", 2021], ["example-chem-gone-ready", 2024], ["example-lean-gone", 2022], ["example-lean-gone-ready", 2023]]) {
    const step = `${id}.R1.H1`;
    state.steps = [{ id: step, parent: id, points: 5, solved: false, statement: "True" }];
    for (const q of [`problem=${id}`, `problem=${id}&force=1`, `problem=${id}&kind=formalize`, `problem=${id}&kind=open`, `problem=${id}&kind=${id.includes("chem") ? "chemistry" : "cs"}`, `problem=${id}&exact=1`, `problem=${step}`, `problem=${step}&force=1`]) {
      const r = await ask(q);
      assert.deepEqual([r.status, r.body.error], [409, "withdrawn"], q);
      assert.match(r.body.hint, new RegExp(`settled in ${year}\\. Pick another problem \\(https://\\S+/${id.includes("chem") ? "chemistry" : "cs"}\\)`), q);
    }
    assert.equal((await ask("kind=step")).body.error, "nothing_matches");
    state.crowd = { [id]: 1000 };
    assert.equal((await ask(`problem=${id}`)).body.error, "withdrawn");
    state.crowd = {};
  }
  state.steps = [];
  assert.deepEqual(state.taken, []);
  for (const q of ["kind=formalize", "kind=open", "kind=any", "kind=cs", "kind=chemistry"]) assert.ok(!(await drawn(q, 60)).some((id) => id.includes("-gone")), q);
});
test("nothing left: the answer speaks of chemistry", async () => {
  state.solved = ["example-chem-lean", "example-chem-ready"];
  const none = (await ask("kind=chemistry")).body, field = (await ask("kind=chemistry&field=graph")).body;
  state.solved = [];
  assert.deepEqual([none.error, field.error], ["nothing_matches", "nothing_matches"]);
  assert.match(none.hint, /No chemistry problem is free right now.*--kind known/);
  assert.match(field.hint, /field named like "graph".*Leave --field out/);
  assert.doesNotMatch(none.hint + field.hint, /level|source|Another field/);
});
test("computer science and the default handout never draw a chemistry problem", async () => {
  assert.ok(!(await drawn("kind=cs", 80)).some((id) => id.startsWith("example-chem")));
});
test("the MCP tool lists the section", async () => {
  const T = await import("../lib/mcp-tools.ts");
  const run = async (args) => JSON.parse((await T.callTool("lts_list_science", args)).text);
  assert.deepEqual(T.MCP_TOOLS.find((x) => x.name === "lts_list_science").inputSchema.properties.section.enum, ["physics", "biology", "cs", "chemistry"]);
  const all = await run({ section: "chemistry", limit: 50 });
  assert.equal(all.total, 6);
  const take = Object.fromEntries(all.items.map((x) => [x.id, x.take]));
  assert.equal(take["example-chem-lean"], "tools/oma.sh next --problem example-chem-lean");
  for (const id of ["example-chem-file", "example-chem-gone", "example-chem-unlisted"]) assert.equal(take[id], null, id);
  assert.match((await run({ section: "chemistry", id: "example-chem-file" })).agent_brief, /Checker not ready yet|checker not ready yet/);
  assert.equal((await run({ section: "chemistry", check: "file" })).total, 1);
  assert.equal((await T.callTool("lts_list_science", { section: "chemistry", id: "nope" })).isError, true);
  assert.equal((await run({ section: "cs", limit: 50 })).total, 9);
});
test("a proved problem is solved in the list of the MCP tool, and is not offered; a read that fails shows it open", async () => {
  const T = await import("../lib/mcp-tools.ts");
  const run = async (args) => JSON.parse((await T.callTool("lts_list_science", { section: "chemistry", ...args })).text);
  state.solved = ["example-chem-ready", "example-chem-file"];   // (a file problem has no Lean proof)
  const one = await run({ id: "example-chem-ready" });
  assert.deepEqual([one.status, one.take], ["solved", null]);
  assert.match(one.proof, /\/p\/example-chem-ready$/);
  assert.match(one.agent_brief, /STATUS: This problem is solved\..*\/p\/example-chem-ready/);
  assert.doesNotMatch(one.agent_brief, /oma\.sh/);
  assert.deepEqual((await run({ status: "settled" })).items.map((x) => x.id), ["example-chem-ready"]);
  const error = console.error; console.error = () => {};
  state.down = true;
  assert.equal((await run({ id: "example-chem-ready" })).status, "open");
  state.down = false; state.solved = []; console.error = error;
});
test("with the section off, no chemistry problem is known and the tool does not name it", () => {
  const out = execFileSync(process.execPath, ["--experimental-strip-types", "--no-warnings", "--input-type=module", "-e", `
    const { GET } = await import(${JSON.stringify(new URL("./cs_desk_stub.mjs", import.meta.url).href)});
    const s = []; for (const q of ["problem=example-chem-lean", "problem=example-chem-file", "kind=chemistry&problem=example-chem-file"]) s.push((await GET(new Request("https://example.invalid/api/desk/next?handle=a-1&" + q))).status);
    const T = await import(${JSON.stringify(new URL("../lib/mcp-tools.ts", import.meta.url).href)});
    s.push(JSON.stringify(T.MCP_TOOLS).includes("hemistry"), (await T.callTool("lts_list_science", { section: "chemistry" })).isError);
    console.log(s.join());`], { env: { ...process.env, CHEMISTRY_ON: "" }, encoding: "utf8" });
  assert.equal(out.trim(), "404,404,404,false,true");
});
