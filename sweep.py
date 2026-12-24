#!/usr/bin/env python3
"""Auto shorter-proof sweep, no LLM: try one-line tactic proofs on merged proofs, many per Lean run.
Usage: sweep.py [chunk_size]   (runs until the candidate list is used up; resumable via auto/done.txt)"""
import importlib.util, os, re, subprocess, sys, time
from pathlib import Path

CI = os.environ.get("SWEEP_CI")  # GitHub Actions shard: no locks, no official check, builds missing imports
G = Path(os.environ.get("SWEEP_OUT", "/Users/brad/Documents/lts-data/solve/golf")); A = G / "auto"; A.mkdir(parents=True, exist_ok=True)
CLONE = Path(os.environ.get("SWEEP_OMA", "/Users/brad/Documents/open-math-agents")); FC = Path(os.environ.get("SWEEP_FC", CLONE / ".oma/formal-conjectures"))
DEADLINE = time.time() + float(os.environ.get("SWEEP_SECONDS", "1e9"))
LOCK = Path("/Users/brad/Documents/lts-data/solve/.lock")
# Scratch compiles get their own slot: a second Lean shares Mathlib's mmapped oleans, so it fits in 8 GiB. Official checks still use LOCK.
LOCK2 = Path("/Users/brad/Documents/lts-data/solve/.lock_sweep")
ENV = dict(os.environ, PATH=f"/Users/brad/Documents/lts-data/bin:{os.environ['HOME']}/.elan/bin:{os.environ['PATH']}")
if CI: LOCK = A / ".lock"; LOCK2 = A / ".lock2"
spec = importlib.util.spec_from_file_location("pl", CLONE / "tools/prooflen.py")
pl = importlib.util.module_from_spec(spec); spec.loader.exec_module(pl)
CHUNK = int(sys.argv[1]) if len(sys.argv) > 1 else 25
TACS = ["rfl", "simp", "omega", "decide", "trivial", "norm_num", "tauto", "aesop", "grind",
        "simp_all", "linarith", "nlinarith", "positivity"]
DONE = A / "done.txt"; WIN = A / "winners.tsv"; LOG = A / "sweep.log"

def log(*a):
    with LOG.open("a") as f: print(time.strftime("%H:%M:%S"), *a, file=f, flush=True)

def show(path):
    if CI:  # shards get a plain file snapshot, not a git clone
        f = CLONE / path
        return f.read_text() if f.exists() else None
    r = subprocess.run(["git", "-C", str(CLONE), "show", f"HEAD:{path}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None

def ids():
    if CI:
        k, n = map(int, os.environ["SWEEP_SHARD"].split("/"))
        out = []
        for f in sorted((CLONE / "proofs").glob("*.lean")):
            size = f.stat().st_size
            if 150 <= size <= 6000: out.append((size, f.stem))
        return [i for _, i in sorted(out, reverse=True)][k::n]
    skip = set(DONE.read_text().split()) if DONE.exists() else set()
    for f in [G / "claims.txt", Path("/Users/brad/Documents/lts-data/solve/log.csv")]:
        if f.exists(): skip |= set(re.findall(r"[\w.\-]+", f.read_text()))
    seen, out = set(), []
    for f in ["sizes.tsv", "sizes2.tsv", "sizes3.tsv", "sizes4.tsv"]:
        for line in (G / f).read_text().splitlines():
            c = line.split("\t")
            n = int(c[0]) if c[0].isdigit() else 0
            i = next((x for x in reversed(c[1:]) if re.match(r"[A-Za-z].*\d", x) and "." in x or x.startswith(("mo-", "oeis-", "mse-", "arxiv-"))), "")
            if 60 <= n <= 4000 and i not in seen and i not in skip and not i.startswith("["):
                seen.add(i); out.append((n, i))
    return [i for _, i in sorted(out, reverse=True)]

THM = re.compile(r"^theorem OMA\.(solution|disproof)\s*:\s*(.*?)\s*:=", re.S | re.M)

def lock(l=LOCK):
    while True:
        try: l.mkdir(); return
        except FileExistsError: time.sleep(10)

STEP = re.compile(r"^(.*\.R\d+)\.H\d+$")

def chain(i, emitted):
    """Source text that defines target i's statement, parents first; each file emitted once per chunk.
    Step statements live in the parent reduction, cut before `theorem main` (its proof is not needed)."""
    m = STEP.match(i)
    if not m:
        path, cut = f"statements/{i}.lean", False
    else:
        red = m.group(1); path, cut = f"reductions/{red}.lean", True
    if path in emitted: return ""
    txt = show(path)
    if txt is None and not m: return ""  # formal-conjectures root: the reduction's own FormalConjectures import supplies it
    if txt is None: raise LookupError(path)
    pre = chain(re.sub(r"\.R\d+$", "", red), emitted) if m else ""
    if cut:
        txt = txt[:txt.find("\ntheorem main")] if "\ntheorem main" in txt else txt
        while True:  # drop modifiers that belonged to `theorem main`
            t = txt.rstrip()
            last = t.rsplit("\n", 1)[-1]
            if re.match(r"(set_option .* in|@\[.*\])$", last): txt = t.rsplit("\n", 1)[0]
            elif t.endswith("-/") and t.rfind("/--") > t.rfind("/-!") and t.rfind("/--") > t.rfind("\n-/", 0, len(t) - 2): txt = t[:t.rfind("/--")]
            else: break
        opened = re.findall(r"^namespace (\S+)", txt, re.M)
        closed = re.findall(r"^end (\S+)", txt, re.M)
        txt += "".join(f"\nend {n}" for n in reversed(opened) if n not in closed) + "\n"
    emitted.add(path)
    return pre + "\n" + txt

def built(imp):
    mod = imp.split()[1]
    if mod == "Mathlib" or mod.startswith("Mathlib."): return True
    if CI: return subprocess.run(["lake", "build", mod], cwd=FC, env=ENV, capture_output=True).returncode == 0
    return (FC / ".lake/build/lib/lean" / (mod.replace("«", "").replace("»", "").replace(".", "/") + ".olean")).exists() or \
        (FC / ".lake/build/lib/lean" / (re.sub(r"«([^»]*)»", lambda m: m.group(1).replace(".", "\0"), mod).replace(".", "/").replace("\0", ".") + ".olean")).exists()

def run_chunk(batch):
    imports, secs, ex, info, emitted = set(), [], [], {}, set()
    for i in batch:
        pf = show(f"proofs/{i}.lean")
        m = THM.search(pf or "")
        if not m: continue
        try: st = chain(i, emitted)
        except LookupError as e: log(i, "missing", e); continue
        head = pf[:m.start()]
        opens = [l for l in head.splitlines() if l.startswith("open ")]
        info[i] = (m.group(1), m.group(2), head)
        need = {l for l in st.splitlines() if l.startswith("import ") and not l.startswith(("import OMAStatements", "import OMAReductions"))}
        if not all(built(l) for l in need): log(i, "skip: import not built", need); continue
        imports |= need
        body = "\n".join(l for l in st.splitlines() if not l.startswith("import "))
        secs.append((i, body, opens, m.group(2)))
    lines, spans = [], []
    for i, body, opens, ty in secs:
        lines += body.splitlines() + [f"section X_{len(spans)}"] + opens
        for t in TACS:
            s = len(lines) + 1 + len(sorted(imports))
            lines += ["set_option maxHeartbeats 40000 in", f"example : {ty} := by {t}"]
            spans.append((i, t, s, len(lines) + len(sorted(imports))))
        lines.append(f"end X_{len(spans)-len(TACS)}")
    src = "\n".join(sorted(imports) + lines) + "\n"
    f = A / f"chunk_{time.time_ns()}.lean"; f.write_text(src)
    lock(LOCK2)
    try:
        r = subprocess.run(["timeout", "1500", "lake", "env", "lean", str(f)], cwd=FC, env=ENV, capture_output=True, text=True)
    finally:
        LOCK2.rmdir()
    out = r.stdout + r.stderr
    if r.returncode == 124: log("chunk timeout", f); return {}
    bad = {int(m.group(1)) for m in re.finditer(rf"{re.escape(str(f))}:(\d+):\d+: error", out)}
    if any(not any(s <= x <= e for _, _, s, e in spans) for x in bad):
        log(f"chunk {f.name} broken outside examples:", out[:300].replace("\n", " "))
        if len(batch) == 1: return {}
        res = {}
        for i in batch: res.update(run_chunk([i]))  # one bad statement must not sink the others
        return res
    wins = {}
    for i, t, s, e in spans:
        if not any(s <= b <= e for b in bad) and i not in wins: wins[i] = t
    log(f"chunk {f.name}: {len(secs)} ids, {len(bad)} error lines, wins {wins}")
    return {i: (t, info[i]) for i, t in wins.items()}

def official(i, new):
    path = CLONE / f"proofs/{i}.lean"; lock()
    try:
        h = subprocess.run(["timeout", "90", "tools/oma.sh", "taken", i], cwd=CLONE, env=ENV, capture_output=True, text=True)
        why = {l.split("\t")[1] for l in h.stdout.splitlines() if "\t" in l}
        if h.returncode and why != {"on_main"}: return f"TAKEN {why}"
        path.write_text(new)
        r = subprocess.run(["tools/oma.sh", "check", i], cwd=CLONE, env=ENV, capture_output=True, text=True)
        return next((l for l in (r.stdout + r.stderr).splitlines() if "ACCEPTED" in l or "REJECTED" in l), "no verdict")
    finally:
        subprocess.run(["git", "-C", str(CLONE), "checkout", "--", f"proofs/{i}.lean"])
        LOCK.rmdir()

def main():
    todo = ids(); log("start", len(todo), "ids")
    for k in range(0, len(todo), CHUNK):
        if time.time() > DEADLINE: log("deadline"); break
        batch = todo[k:k + CHUNK]
        for i, (t, (form, ty, head)) in run_chunk(batch).items():
            new = f"{head}theorem OMA.{form} : {ty} := by {t}\n"
            old = show(f"proofs/{i}.lean")
            o, n = len(pl.canonicalize(old)), len(pl.canonicalize(new))
            if not pl.shorter(o, n) or pl.missing_headers(old, new): log(i, "not shorter or headers", o, n); continue
            (G / f"{i}.lean").write_text(new)
            v = "CI-compiled" if CI else official(i, new); log(i, t, o, n, v)
            with WIN.open("a") as f: print(i, t, n, o, v, sep="\t", file=f)
            if v.startswith("ACCEPTED"):
                p = Path("/Users/brad/Documents/lts-data/solve/progress_golf.md")
                s = p.read_text().replace("ACCEPTED\n", f"ACCEPTED\n\n- {i}: {n} vs {o} counted chars (auto sweep `by {t}`), {G}/{i}.lean, {v}\n", 1)
                p.write_text(s)
        with DONE.open("a") as f: print(*batch, sep="\n", file=f)
    log("end")

if __name__ == "__main__":
    main()
