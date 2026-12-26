"""Wrong inputs must fail.  py -3.11 controls.py   Each line should say refused, except the first, which is untouched."""
import os, subprocess, sys, concurrent.futures as F
import certify3 as C, trees as T
W = os.path.join(T.HERE, "work"); base = "T3_38"; stem = lambda k: os.path.join(W, "ctl_" + k)
T.write("T3", 38, stem("untouched")); ls = open(stem("untouched") + ".tree").read().rstrip("\n").split("\n")
n = 273; k = int(ls[0].split()[2]); s = n + 3 + k; first = lambda p: next(i for i in range(s, len(ls)) if ls[i].startswith(p))
def alt(name, f): v = list(ls); f(v); open(stem(name) + ".tree", "w", newline="\n").write("\n".join(v) + "\n"); return name
def swap(v, i, a, b): t = v[i].split(); t[a], t[b] = t[b], t[a]; v[i] = " ".join(t)
def flip(v): i = first("F"); t = v[i].split(); t[2] = str(1 - int(t[2])); v[i] = " ".join(t)
def row(v): i = first("F"); t = v[i].split(); t[3] = str((int(t[3]) + 1) % n); v[i] = " ".join(t)
def early(v): v[first("Y")] = "L"; del v[first("Y"):]                              # stop at once: the solver would need the whole type
def wrongsym(v):                                                                    # a later split using a symmetry that moves the choices
    i = [i for i in range(s, len(v)) if v[i].startswith("Y")][1]; t = v[i].split(); used = set(t[2:]); t[2] = next(str(j) for j in range(1, k) if str(j) not in used); v[i] = " ".join(t)
def fewreps(v): v[n + 2] = " ".join(v[n + 2].split()[:20])
def twolines(v): a, b = v[1].split(), v[2].split(); a[3], b[3] = b[3], a[3]; v[1], v[2] = " ".join(a), " ".join(b)
names = ["untouched", alt("line-table-changed", twolines), alt("g-changed", lambda v: swap(v, n + 1, 5, 9)), alt("extra-symmetry-changed", lambda v: swap(v, n + 4, 5, 9)),
         alt("forced-value-flipped", flip), alt("forced-by-wrong-line", row), alt("symmetry-breaks-case", wrongsym), alt("script-cut-short", lambda v: v.pop()),
         alt("too-few-lines-in-formula", fewreps), alt("fake-success-in-script", lambda v: v.__setitem__(first("Y"), "x order 16 symmetry-order 3 cap 4 symmetries 1 symmetry-splits 1 leaves 1 proof-steps 1 VERIFIED")),
         alt("wrongly-called-broken", lambda v: v.__setitem__(first("Y"), "B 0"))]
# a solved plane: ask for a proof that the case holding a known set is impossible
import numpy as np, json
r = next(r for r in map(json.loads, open(os.path.join(T.E, "hunt.jsonl"))) if r["plane"] == "T7" and r["group"] == "C3" and "set" in r and r["type"][0] == "#"); c = int(r["type"][1:])
L = T.S.load("T7"); g = T.gmap("T7", c); Z = set(r["set"]); J = lambda v: " ".join(str(int(a)) for a in v)
open(stem("case-with-a-real-set") + ".tree", "w", newline="\n").write("\n".join([f"4 {n} 0"] + [J(l) for l in L] + [J(g), J(range(n))] + [f"X {p}" for p in sorted(Z) if p == min(p, g[p], g[g[p]])] + ["L"]) + "\n")
names.append("case-with-a-real-set")
if len(sys.argv) > 1: names = sys.argv[1:]
def go(k):
    try: r = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-order3/CheckCases.lean", T.X.E.CAD.replace("\\", "/"), f"erdos1159-order3/work/ctl_{k}"], cwd=C.ROOT, env=C.ENV, capture_output=True, text=True, timeout=240, creationflags=0x4000); last = r.stdout.strip().split("\n")[-1]; r = ("ACCEPTED " if C.accepted(f"erdos1159-order3/work/ctl_{k}", r.returncode, last) else "refused  ") + last.split("/")[-1]
    except subprocess.TimeoutExpired: r = "no answer in 240 s"
    return k, r[:170]
with F.ThreadPoolExecutor(3) as ex:
    for k, r in ex.map(go, names): print(f"{k:28s} {r}", flush=True)
