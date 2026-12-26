"""Write the case-splitting script for an order-3 type, for CheckCases.lean to check.  py -3.11 trees.py PLANE#C...

Walks the same tree as ../erdos1159/order3.py (it stops exactly at the cases saved in ../erdos1159/cases/), and writes the
reason for every step: which line forces a value, which symmetries justify a split. Nothing here is trusted by Lean.
"""
import gzip, os, sys
import numpy as np
from numba import njit
HERE = os.path.dirname(os.path.abspath(__file__)); E = os.path.join(os.path.dirname(HERE), "erdos1159"); sys.path.insert(0, E)
import search as S, split as X, sweep as W, order3 as O, classes as K, json

@njit
def trace(U, x, out):
    """split.propagate, also recording (unknown, value, row). Returns (count, broken row or -1)."""
    n, m = U.shape; again = True; k = 0
    while again:
        again = False
        for i in range(n):
            c = 0; free = 0
            for o in range(m):
                a = U[i, o]
                if a:
                    if x[o] == 1: c += a
                    elif x[o] < 0: free += 1
            if c > 4 or (c == 0 and free == 0): return k, i
            if free == 0: continue
            for o in range(m):
                if U[i, o] and x[o] < 0 and c + U[i, o] > 4: x[o] = 0; again = True; free -= 1; out[k] = (o, 0, i); k += 1
            if c == 0:
                if free == 0: return k, i
                if free == 1:
                    for o in range(m):
                        if U[i, o] and x[o] < 0: x[o] = 1; again = True; out[k] = (o, 1, i); k += 1
    return k, -1

def gmap(name, c):
    g = np.array(json.load(open(os.path.join(E, "classes.json")))[name.lstrip("d")][c][1])
    return dual(name, [g])[0]

def dual(name, H):
    if name[0] != "d": return H
    T = S.load(name[1:]); LI = {tuple(sorted(l)): i for i, l in enumerate(T.tolist())}
    return [np.array([LI[tuple(sorted(h[l]))] for l in T]) for h in H]

def write(name, c, stem):
    L, orb, U, Q = X.setup(name, c); R = W.types(name, L)[c][3]; m = U.shape[1]; g = gmap(name, c)
    assert (orb[g] == orb).all()
    first = np.array([np.nonzero(orb == o)[0][0] for o in range(m)])
    row = [int(np.nonzero((np.array([np.bincount(orb[l], minlength=m) for l in L]) == u).all(1))[0][0]) for u in U]
    P = {}                                                          # a map of the plane for each leftover symmetry
    for h in dual(name, X.normaliser(name, c)): P.setdefault(tuple(orb[h[first]]), h)
    saved = set(gzip.open(os.path.join(E, "cases", f"{name}_{c}.txt.gz"), "rt").read().split()); hit = set()
    used = {}; out = []; buf = np.empty((3 * m, 3), np.int64)
    def forced(x):
        k, b = trace(U, x, buf); out.extend(f"F {first[o]} {v} {row[i]}" for o, v, i in buf[:k])
        if b >= 0: out.append(f"B {row[b]}")
        return b < 0
    def look(x):
        """split.lookahead, recording each value set because the other way breaks."""
        changed = True; pick = -2
        while changed:
            changed = False; best = -1.0; pick = -2
            for o in range(m):
                if x[o] >= 0: continue
                y = x.copy(); y[o] = 1; a = X.propagate(U, y); z = x.copy(); z[o] = 0; b = X.propagate(U, z)
                if not a and not b:
                    out.append(f"X {first[o]}")
                    for v in (1, 0): w = x.copy(); w[o] = v; assert not forced(w)
                    return -1
                if not a or not b: stack_look.append((x.copy(), o, a)); x[:] = y if a else z; changed = True; emit_look(); continue
                p = (y >= 0).sum() - (x >= 0).sum(); q = (z >= 0).sum() - (x >= 0).sum(); v = p * q * 1.0 + p + q
                if v > best: best = v; pick = o
        return pick
    stack_look = []; pending = []                                   # `pending`: "out" halves still to be written after an "in" half
    def emit_look():
        x, o, inside = stack_look.pop(); out.append(f"X {first[o]}")
        if inside: pending.append((x, o)); w = x; w = w.copy(); w[o] = 1; assert forced(w)
        else: w = x.copy(); w[o] = 1; assert not forced(w); w = x.copy(); w[o] = 0; assert forced(w)
    def walk(x, H):
        x = x.copy()
        if not forced(x): return
        t = O.text(x)
        if len(H) == 1 and (x < 0).sum() <= O.LEAF and t in saved: hit.add(t); out.append("L"); return
        if len(H) > 1:
            best = None
            for o in np.nonzero(x < 0)[0]:
                Z = np.unique(H[:, o])
                if Z[0] == o:
                    w = (U[:, o] > 0).sum() * len(Z)
                    if len(Z) > 1 and (best is None or w > best[0]): best = w, o, Z
            if best:
                _, o, Z = best; ids = []
                for q in Z:
                    key = tuple(H[np.nonzero(H[:, o] == q)[0][0]]); ids.append(used.setdefault(key, len(used)))
                out.append(f"Y {first[o]} " + " ".join(map(str, ids)))
                y = x.copy(); y[o] = 1; walk(y, H[H[:, o] == o]); z = x.copy(); z[Z] = 0; walk(z, H); return
        n0 = len(pending); o = look(x)
        if o == -2: raise RuntimeError("look-ahead filled everything in")
        if o >= 0:
            out.append(f"X {first[o]}")
            for v in (1, 0): y = x.copy(); y[o] = v; walk(y, H[:1])
        while len(pending) > n0:                                    # halves owed, innermost first
            w, q = pending.pop(); w = w.copy(); w[q] = 0; assert not forced(w)
    walk(np.full(m, -1), Q); assert hit == saved, (len(hit), len(saved))
    seen = set(); reps = []
    for i, l in enumerate(L):
        k = np.bincount(orb[l], minlength=m).tobytes()
        if k not in seen: seen.add(k); reps.append(i)
    J = lambda v: " ".join(str(int(a)) for a in v)
    with open(stem + ".tree", "w", newline="\n") as f:
        f.write("\n".join([f"4 {len(L)} {len(used)}"] + [J(l) for l in L] + [J(g), J(reps)] + [J(P[k]) for k in used] + out) + "\n")
    return dict(leaves=len(saved), symmetries=len(used), script_lines=len(out))

if __name__ == "__main__":
    for a in sys.argv[1:]:
        n, c = a.split("#"); print(a, write(n, int(c), os.path.join(HERE, "work", f"{n}_{c}")), flush=True)
