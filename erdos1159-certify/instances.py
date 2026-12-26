"""Write one .inst file per symmetry type for Check1159.lean, and list them.
An instance is the plane's line table, the symmetry g as a map on points, and one line per orbit of g on lines."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); E = os.path.join(os.path.dirname(HERE), "erdos1159"); sys.path.insert(0, E)
import search as S

def gens(name, L):
    """(type id, order, g on the points of this plane), same order and ids as sweep.types."""
    T = S.load(name[1:]) if name[0] == "d" else None
    LI = {tuple(sorted(l)): i for i, l in enumerate(T.tolist())} if T is not None else None
    for c, (k, g) in enumerate(json.load(open(os.path.join(E, "classes.json")))[name.lstrip("d")]):
        g = np.array(g)
        if T is not None: g = np.array([LI[tuple(sorted(g[l]))] for l in T])
        yield f"#{c}", int(k), g

def text(L, g, cap=4):
    idx = {tuple(sorted(l)): i for i, l in enumerate(L.tolist())}; seen = set(); reps = []
    for i in range(len(L)):
        if i in seen: continue
        reps.append(i); j = i
        while j not in seen: seen.add(j); j = idx[tuple(sorted(int(g[p]) for p in L[j]))]
    rows = [f"{cap} {len(L)}"] + [" ".join(map(str, l)) for l in L.tolist()] + [" ".join(str(int(x)) for x in g), " ".join(map(str, reps))]
    return "\n".join(rows) + "\n"
