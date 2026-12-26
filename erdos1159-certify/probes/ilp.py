"""Exact attempt on one symmetry type with HiGHS (scipy.optimize.milp), optionally split by set size k.
python ilp.py PLANE TYPE_ID LIMIT [k|all|none]"""
import sys, time, json
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import os
E = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "erdos1159")
sys.path.insert(0, E)
import search as S, sweep as W

def model(R, sizes, cap, k):
    U, w = np.unique(R, axis=0, return_counts=True); nr, m = U.shape; nv = m + nr * cap
    A = lil_matrix((2 * nr + (2 if k else 0), nv)); lo = []; hi = []
    for r in range(nr):
        for i in range(cap): A[r, m + r * cap + i] = 1
        lo.append(1); hi.append(1)
    for r in range(nr):
        A[nr + r, :m] = U[r]
        for i in range(cap): A[nr + r, m + r * cap + i] = -(i + 1)
        lo.append(0); hi.append(0)
    if k:
        A[2 * nr, :m] = sizes; lo.append(k); hi.append(k)
        for r in range(nr):
            for i in range(cap): A[2 * nr + 1, m + r * cap + i] = w[r] * i * (i + 1)
        lo.append(k * (k - 1)); hi.append(k * (k - 1))
    ub = np.ones(nv); ub[:m] = (R.max(axis=0) <= cap)
    return A.tocsr(), np.array(lo), np.array(hi), ub, m

def solve(R, sizes, cap, k, limit):
    A, lo, hi, ub, m = model(R, sizes, cap, k)
    r = milp(np.zeros(A.shape[1]), constraints=LinearConstraint(A, lo, hi), integrality=np.ones(A.shape[1]), bounds=Bounds(0, ub), options=dict(time_limit=limit, disp=False))
    if r.status == 2: return "UNSAT", None
    if r.status == 0 or (r.x is not None and r.status == 1): return "SAT", [j for j in range(m) if r.x[j] > .5]
    return "?", None

if __name__ == "__main__":
    name, tid, limit = sys.argv[1], sys.argv[2], float(sys.argv[3]); mode = sys.argv[4] if len(sys.argv) > 4 else "none"
    L = S.load(name); n = len(L)
    for key, tag, orb, R, ex in W.types(name, L):
        if key != tid: continue
        sizes = np.bincount(orb); ks = [0] if mode == "none" else range(25, 45) if mode == "all" else [int(mode)]
        for k in ks:
            t = time.time(); v, x = solve(R, sizes, 4, k, limit)
            if x is not None:
                Z = [p for p in range(n) if orb[p] in set(x)]; ok, h = S.verify(L, Z, 4); assert ok, h; v += f" size {len(Z)} {h}"
            print(json.dumps(dict(plane=name, type=key, group=tag, orbits=int(orb.max() + 1), k=k, verdict=v, seconds=round(time.time() - t, 1))), flush=True)
