"""Export the 40 open order-3 types plus 3 solved-plane controls as neutral instance files for a clean-room check."""
import json, os, random, sys
import numpy as np
LAB = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, os.path.join(LAB, "erdos1159")); sys.path.insert(0, os.path.join(LAB, "erdos1159-certify"))
import search as S, instances as I
OUT = sys.argv[1]; KEY = sys.argv[2]
OPEN = "T1 T3 dT3 T4 dT4 T5 dT5 T6 dT6 D1 dD1 D3 D2 dD2".split()
want = []
cl = json.load(open(os.path.join(LAB, "erdos1159", "classes.json")))
for n in OPEN:
    for c, (k, _) in enumerate(cl[n.lstrip("d")]):
        if k == 3: want.append((n, c, "open"))
assert len(want) == 40, len(want)
want += [("T7", 8, "control"), ("D0", 26, "control"), ("T2", 13, "control")]
random.Random(1159).shuffle(want)
os.makedirs(OUT, exist_ok=True); key = {}; cache = {}
for i, (n, c, kind) in enumerate(want, 1):
    if n not in cache: cache[n] = S.load(n)
    L = cache[n]
    g = next(g for t, k, g in I.gens(n, L) if t == f"#{c}")
    assert L.shape == (273, 17) and sorted(g.tolist()) == list(range(273))
    lines = {tuple(sorted(l)) for l in L.tolist()}
    assert all(tuple(sorted(int(g[p]) for p in l)) in lines for l in L.tolist()), "not a symmetry"
    g3 = g[g[g]]; assert (g3 == np.arange(273)).all() and not (g == np.arange(273)).all(), "order not 3"
    rows = ["273 17"] + [" ".join(map(str, sorted(l))) for l in L.tolist()] + [" ".join(str(int(x)) for x in g)]
    open(os.path.join(OUT, f"inst{i:02d}.txt"), "w", newline="\n").write("\n".join(rows) + "\n")
    key[f"inst{i:02d}"] = dict(plane=n, type=f"#{c}", kind=kind)
json.dump(key, open(KEY, "w"), indent=1)
print(len(key), "instances;", sum(v["kind"] == "control" for v in key.values()), "controls")
