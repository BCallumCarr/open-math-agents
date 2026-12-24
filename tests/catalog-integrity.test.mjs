import test from "node:test";
import { createHash } from "node:crypto";
import { DatabaseSync } from "node:sqlite";
import { gzipSync } from "node:zlib";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

test("the catalogue copies the original theorem signature without its proof", t => {
  const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "oma-catalog-"));
  t.after(() => fs.rmSync(cwd, { recursive: true, force: true }));
  for (const dir of ["statements", "data"]) fs.mkdirSync(path.join(cwd, dir));

  const expected = {};
  function check(id, source, signature) {
    fs.writeFileSync(path.join(cwd, "statements", id + ".lean"), source);
    expected[id] = signature;
  }

  const target = 'theorem main : ∀ sorry₀ : ℕ, let x := sorry₀; let sorry℘ := x; let y := sorry℘; let h : 0 < 5 := by decide\n  "x := by sorry" = "x := by sorry" ∧ ∀ «n--m» : ℕ, «n--m» < 5';
  const comment = "/- 🧮 /- nested -/ theorem main : False := by sorry -/\n";
  for (const [i, body] of ["sorry", "by\n  sorry", "by /- reason -/ sorry"].entries())
    check("nested" + i, comment + target + " := " + body + "\n-- := sorry\n", target);

  const binders = "theorem main {α : Type} [Inhabited α] (n : α) : n = n";
  check("binders", "theorem main₁ : True := by trivial\n" + binders + " := by sorry", binders);
  const chars = `theorem main : ∀ c : Char, c ≠ '«' → c ≠ '"' → c.toNat ≠ 34`;
  check("chars", chars + " := by sorry", chars);
  const strings = 'theorem\n  main : "--" = "--"';
  check("strings", strings + " /- proof -/ := sorry", strings);
  const raw = "theorem main : quoted.length = 3";
  check("raw", 'def quoted : String := r#"a"b"#\n' + raw + " := by sorry", raw);

  const simple = "theorem main : (1 : Nat) < 2";
  check("opener", "/-/- test -/\n" + simple + " := by sorry", simple);
  for (const [i, next] of [
    "abbrev Bound := Nat", "private def Bound := Nat", "@[simp] def bound := 2", "section\nend",
    "open scoped Classical\nend OMA", "open Nat\nexample: True := by trivial", "example: True := by trivial",
  ].entries()) check("after" + i, simple + " := by sorry\n" + next, simple);
  for (const [i, next] of ["theorem main_aux : True", "example : True", "example: True", "example(n : Nat) : True", "abbrev Bound : Nat"].entries())
    check("neighbor" + i, simple + " := by decide\n" + next + " := by sorry", "");
  check("where", simple + " := by exact aux\nwhere\n  aux : (1 : Nat) < 2 := by sorry", "");
  check("local", "theorem main : let h : True := by sorry; True := by trivial", "");
  check("localOpen", "theorem main : let k : Nat := by sorry\nopen Nat in\nk < k + 1 := by exact Nat.lt_succ_self _", "");
  check("proof", "theorem main : True := by\n  have h : True := by sorry\n  exact h", "");
  check("two", "theorem main : let h : True := by sorry; True := by sorry", "");

  const script = fileURLToPath(new URL("../scripts/build_statements.mjs", import.meta.url));
  execFileSync(process.execPath, [script], { cwd });
  const result = JSON.parse(fs.readFileSync(path.join(cwd, "data/statements.json"), "utf8"));
  for (const [id, signature] of Object.entries(expected)) assert.equal(result[id].lean, signature, id);
});

test("catalogue versions track each partition independently and cuts preserve Unicode", t => {
  const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "oma-data-"));
  t.after(() => fs.rmSync(cwd, { recursive: true, force: true }));
  for (const dir of ["scripts", "lib", "data", "public", "content"]) fs.mkdirSync(path.join(cwd, dir));
  for (const file of ["scripts/build_data.mjs", "scripts/cs_lean_rows.mjs", "scripts/chemistry_rows.mjs", "scripts/rewrites.mjs", "lib/levelcore.ts"])
    fs.copyFileSync(new URL("../" + file, import.meta.url), path.join(cwd, file));
  const write = (file, value) => fs.writeFileSync(path.join(cwd, file),
    file.endsWith(".gz") ? gzipSync(JSON.stringify(value)) : JSON.stringify(value));
  const read = file => fs.readFileSync(path.join(cwd, file), "utf8");

  // Straddle the detail JSON boundary, then the search prefix boundary.
  const first = "x".repeat(11999 - '{"statement":"'.length) + "𝒜";
  const searchable = first.padEnd(11999, "y");
  const statement = searchable + "𝒝";
  const source = " ".repeat(11999) + "𝒜";
  write("data/catalog.json", { meta: { upstreamCommit: "a".repeat(40) }, problems: [] });
  write("data/extra.json", { problems: [{ id: "p", source: "Test", title: "x".repeat(69) + "𝒜", statement }] });
  write("data/extra2.json", { rows: [] });
  write("data/status_overrides.json", { entries: [] });
  write("content/open_review.json", {});
  write("data/fc_files.json.gz", { file: source });

  function build(lean, question, statementV2) {
    write("data/statements.json", { p: { lean, decl: "Test.main", statementV2 } });
    write("data/extra3.json.gz", { meta: { total: 1 }, rows: [[1, "T", [], [], 1, 2, 0, "2020", "A", question]] });
    execFileSync(process.execPath, ["scripts/build_data.mjs"], { cwd });
    return ["", "-mo"].map(part => {
      const sql = read("data/gen/catalog" + part + ".sql");
      const version = read("data/gen/version" + part + ".txt").trim();
      const body = sql.slice(0, sql.lastIndexOf("INSERT OR REPLACE INTO meta"));
      assert.ok(version.endsWith("-" + createHash("sha256").update(body).digest("hex")));
      assert.ok(sql.endsWith("'" + version + "');\n"));
      return version;
    });
  }

  const a = build("x < y", "old"), b = build("x ≤ y", "old"), c = build("x ≤ y", "new");
  assert.deepEqual(c, build("x ≤ y", "new"));
  assert.notEqual(a[0], b[0]);
  assert.equal(a[1], b[1]);
  assert.equal(b[0], c[0]);
  assert.notEqual(b[1], c[1]);

  const edition = { submissionTarget: false, terms: ["33876594618751675611"] };
  const cards = read("data/gen/cards.json");
  const [core, mo] = build("x ≤ y", "new", edition);
  assert.notEqual(core, c[0]);
  assert.equal(mo, c[1]);
  assert.equal(read("data/gen/cards.json"), cards);

  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  db.exec(read("data/gen/catalog.sql"));
  const join = sql => db.prepare(sql).all().map(row => row.text).join("");
  const detail = JSON.parse(join("SELECT data AS text FROM problem ORDER BY part"));
  assert.equal(detail.statement, statement);
  assert.equal(detail.lean, "x ≤ y");
  assert.deepEqual(detail.statementV2, edition);
  assert.equal(join("SELECT content AS text FROM upstream_file ORDER BY part"), source);
  assert.equal(db.prepare("SELECT statement FROM fts").get().statement, searchable);
  assert.equal(JSON.parse(read("public/map-data.json")).rows.find(r => r[0] === "p")[1], "x".repeat(69));
});

test("OEIS editions preserve submission targets and exact decimal terms", t => {
  const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "oma-editions-"));
  t.after(() => fs.rmSync(cwd, { recursive: true, force: true }));
  for (const dir of ["statements", "data"]) fs.mkdirSync(path.join(cwd, dir));
  const root = new URL("../", import.meta.url);
  const { records } = JSON.parse(fs.readFileSync(new URL("docs/oeis-v2/index.json", root)));
  for (const { id } of Object.values(records)) {
    const file = `statements/${id}.lean`;
    fs.copyFileSync(new URL(file, root), path.join(cwd, file));
  }
  function build() {
    execFileSync(process.execPath, [fileURLToPath(new URL("scripts/build_statements.mjs", root))], { cwd, stdio: "pipe" });
    return JSON.parse(fs.readFileSync(path.join(cwd, "data/statements.json")));
  }
  const out = build();
  assert.equal(Object.keys(out).length, 16);
  const changed = ["A006848", "A088753", "A299285", "A331940"];
  let cells = 0;
  for (const [name, { id, index, before, after, path: module }] of Object.entries(records)) {
    const { statementV2: v, lean, decl, file } = out[id];
    assert.equal(file, `statements/${id}.lean`);
    assert.equal(decl, `OMA.S_${id.replace("-", "_")}.main`);
    // A later statement PR can legitimately supersede a reviewed binding.
    const src = fs.readFileSync(path.join(cwd, file), "utf8").replaceAll("\r\n", "\n");
    const blob = execFileSync("git", ["hash-object", "--stdin"], { input: src, encoding: "utf8" }).trim();
    cells += index[1] - index[0] + 1;
    if (blob !== records[name].blobs[file]) {
      assert.equal(v, undefined, name);
      continue;
    }
    assert.ok(lean.startsWith("theorem main :"));
    assert.equal(v.submissionTarget, false);
    assert.deepEqual([v.start, v.start + v.terms.length - 1], index);
    assert.deepEqual([v.originalLast, v.terms.at(-1)], [before, after]);
    assert.equal(v.terms.join(",").slice(0, 200), [...v.terms.slice(0, -1), before].join(","));
    const text = fs.readFileSync(new URL("docs/oeis-v2/" + module, root), "utf8");
    assert.ok(text.includes("= [" + v.terms.join(", ") + "] := by"));
    assert.equal(v.successor, changed.includes(name));
    if (v.successor) {
      assert.equal(v.decl, name + ".successorV2");
      assert.equal(v.lean, `lookupV2 ${index[1]} = some (${after} : ℤ)`);
    } else {
      assert.equal(v.decl, name + ".Repaired.checked");
      assert.equal(v.lean, lean.slice("theorem main :".length).trim().replaceAll("\r\n", "\n"));
    }
  }
  assert.equal(cells, 633);
  // A later statement change must not inherit an edition checked against different bytes.
  fs.appendFileSync(path.join(cwd, out["oeis-a143105"].file), "\n-- revised\n");
  const revised = build();
  assert.equal(revised["oeis-a143105"].statementV2, undefined);
  assert.equal(revised["oeis-a143105"].lean, out["oeis-a143105"].lean);
  assert.deepEqual(revised["oeis-a088753"], out["oeis-a088753"]);
});
