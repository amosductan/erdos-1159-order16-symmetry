"""Lean-checked proof for every order-3 verdict.  py -3.11 certify3.py run WORKERS [PLANE#C...]   (resumable)
py -3.11 certify3.py coverage     recount certs3.jsonl against ../erdos1159 (does not rerun Lean); exit 0 only if complete

For each type: trees.py writes the script, CheckCases.lean checks it, one JSON line goes to certs3.jsonl.
"""
import concurrent.futures as F, hashlib, json, os, re, subprocess, sys, time
import trees as T
OUT = os.path.join(T.HERE, "certs3.jsonl"); ROOT = os.path.dirname(T.HERE)
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])

def rows(): return [json.loads(l) for l in open(OUT)] if os.path.exists(OUT) else []
def instance(n, c):
    """Hash of what the statement is about: the line table and the symmetry."""
    return hashlib.sha256("\n".join(" ".join(map(str, map(int, r))) for r in list(T.S.load(n)) + [T.gmap(n, c)]).encode()).hexdigest()
def file_instance(path):
    ls = open(path).read().split("\n"); n = int(ls[0].split()[1]); return hashlib.sha256("\n".join(ls[1:n + 2]).encode()).hexdigest()

KEYS = ("order", "symmetry-order", "cap", "symmetries", "symmetry-splits", "leaves", "proof-steps")
def accepted(stem, code, last):
    """The numbers from a success line, or None. Needs exit code 0 and the whole line in the exact expected form."""
    m = re.fullmatch(re.escape(stem) + "".join(f" {k} (\\d+)" for k in KEYS) + " VERIFIED", last)
    return dict(zip(KEYS, map(int, m.groups()))) if m and code == 0 else None

def one(a):
    n, c = a[0], a[1]; t = time.time(); stem = f"erdos1159-order3/work/{n}_{c}"; full = os.path.join(ROOT, stem)
    subprocess.run([sys.executable, os.path.join(T.HERE, "trees.py"), f"{n}#{c}"], check=True, capture_output=True, text=True, creationflags=0x4000)
    sha = file_instance(full + ".tree"); lines = sum(1 for _ in open(full + ".tree")) - 276
    with open(full + ".log", "w") as log:
        code = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-order3/CheckCases.lean", T.X.E.CAD.replace("\\", "/"), stem], cwd=ROOT, env=ENV, stdout=log, stderr=subprocess.STDOUT, creationflags=0x4000).returncode
    k = open(full + ".log").read().split("\n"); w = ([l for l in k if l.strip()] or ["none"])[-1]; got = accepted(stem, code, w); ok = got is not None
    r = dict(plane=n, type=f"#{c}", inst_sha256=sha, result="VERIFIED" if ok else w[:200], **(got or {}))
    r["seconds"] = round(time.time() - t)
    for e in (".cnf", ".lrat") + ((".tree", ".log") if ok else ()):
        if os.path.exists(full + e): os.remove(full + e)
    return r

def coverage():
    cases = {(r["plane"], r["type"]): r["refuted"] for r in map(json.loads, open(T.O.OUT)) if r["verdict"] == "UNSAT"}; want = set(cases); full = {(n, f"#{c}") for n, c in T.O.types(T.O.OPEN)}
    good = {(r["plane"], r["type"]) for r in rows() if r["result"] == "VERIFIED" and (r["order"], r["symmetry-order"], r["cap"]) == (16, 3, 4) and r["leaves"] == cases.get((r["plane"], r["type"])) and r["inst_sha256"] == instance(r["plane"], int(r["type"][1:]))}
    print("order-3 types in classes.json:", len(full), "| ruled out in order3.jsonl:", len(want), "| VERIFIED for today's tables:", len(good), "| missing:", sorted(full - good), "| left over:", sorted(good - full))
    v = [r for r in rows() if r["result"] == "VERIFIED"]; print("cases", sum(r["leaves"] for r in v), "| proof steps", f"{sum(r['proof-steps'] for r in v):,}", "| hours of one-core work", round(sum(r["seconds"] for r in v) / 3600, 1), "| not verified:", [r for r in rows() if r["result"] != "VERIFIED"])
    return 0 if full == want == good and len(rows()) == len(full) else 1      # one row per type, no extras

if __name__ == "__main__":
    os.makedirs(os.path.join(T.HERE, "work"), exist_ok=True)
    if sys.argv[1] == "coverage": sys.exit(coverage())
    subprocess.run(["lake", "build", "LeanMathLab.Erdos1159.Cases"], cwd=ROOT, env=ENV, check=True, capture_output=True)   # compiled files must match the source
    todo = [(a.split("#")[0], int(a.split("#")[1])) for a in sys.argv[3:]] or T.O.types(T.O.OPEN)
    done = {(r["plane"], r["type"]): r["inst_sha256"] for r in rows() if r["result"] == "VERIFIED"}
    todo = [a for a in todo if done.get((a[0], f"#{a[1]}")) != instance(*a)]; print(len(todo), "to do", flush=True)
    with F.ThreadPoolExecutor(int(sys.argv[2])) as ex:
        for f in F.as_completed([ex.submit(one, a) for a in todo]):
            r = f.result()
            with open(OUT, "a") as h: h.write(json.dumps(r) + "\n")
            print(time.strftime("%H:%M"), r, flush=True)
    print("ALLDONE", flush=True)
