"""Focused weighted local search, no symmetry assumed: find S with 1 <= |S & line| <= CAP for every line.
python focus.py PLANE SECONDS SEED [CAP]
Reads planes through the loader in ../erdos1159 (read-only import)."""
import sys, time, json, os, collections
import numpy as np
from numba import njit
import os
E = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "erdos1159")
sys.path.insert(0, E)
import search as S

@njit(cache=True)
def run(L, PL, cap, steps, seed, noise, tenure, k0, x, w):
    np.random.seed(seed); nl, q1 = L.shape; n = PL.shape[0]
    c = np.zeros(nl, np.int64)
    for p in range(n):
        if x[p]:
            for j in range(q1): c[PL[p, j]] += 1
    viol = np.zeros(nl, np.int64); pos = -np.ones(nl, np.int64); nv = 0
    for l in range(nl):
        if c[l] < 1 or c[l] > cap: pos[l] = nv; viol[nv] = l; nv += 1
    tabu = np.zeros(n, np.int64); best = nv; bx = x.copy(); cand = np.zeros(q1, np.int64); dl = np.zeros(q1, np.int64)
    for it in range(1, steps + 1):
        if nv == 0: return 0, x, it
        l = viol[np.random.randint(nv)]; add = c[l] == 0; nc = 0
        for j in range(q1):
            p = L[l, j]
            if add or x[p]: cand[nc] = p; nc += 1
        bd = 1 << 60; nb = 0; pick = -1
        for i in range(nc):
            p = cand[i]; d = 0
            for j in range(q1):
                m = PL[p, j]
                if add:
                    if c[m] == 0: d -= w[m]
                    elif c[m] >= cap: d += w[m]
                else:
                    if c[m] == 1: d += w[m]
                    elif c[m] > cap: d -= w[m]
            dl[i] = d
            if tabu[p] > it: continue
            if d < bd: bd = d; nb = 1; pick = p
            elif d == bd:
                nb += 1
                if np.random.randint(nb) == 0: pick = p
        if pick < 0 or np.random.random() < noise: pick = cand[np.random.randint(nc)]
        elif bd >= 0:
            for i in range(nv): w[viol[i]] += 1          # stuck: make the violated lines heavier
        sg = 1 if add else -1; x[pick] = add; tabu[pick] = it + tenure + np.random.randint(tenure)
        for j in range(q1):
            m = PL[pick, j]; c[m] += sg; bad = c[m] < 1 or c[m] > cap
            if bad and pos[m] < 0: pos[m] = nv; viol[nv] = m; nv += 1
            elif not bad and pos[m] >= 0:
                nv -= 1; t = viol[nv]; viol[pos[m]] = t; pos[t] = pos[m]; pos[m] = -1
        if nv < best: best = nv; bx[:] = x
    return best, bx, steps

def setup(name):
    L = S.load(name).astype(np.int64); n = len(L); PL = np.zeros((n, L.shape[1]), np.int64); f = np.zeros(n, np.int64)
    for i, l in enumerate(L):
        for p in l: PL[p, f[p]] = i; f[p] += 1
    assert (f == L.shape[1]).all(); return L, PL

if __name__ == "__main__":
    name, secs, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); cap = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    if os.name == "nt":
        import ctypes; k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
    L, PL = setup(name); n = len(L); rng = np.random.default_rng(seed); t0 = time.time(); tries = 0; hist = collections.Counter(); tot = 0
    while time.time() - t0 < secs:
        x = rng.random(n) < rng.uniform(.08, .13); w = np.ones(n, np.int64)
        noise = float(rng.choice([0.0, 0.01, 0.03])); ten = int(rng.choice([2, 4, 8]))
        b, bx, it = run(L, PL, cap, 3_000_000, int(rng.integers(1 << 30)), noise, ten, 0, x, w); tries += 1; hist[int(b)] += 1; tot += it
        if b == 0:
            Z = [int(p) for p in np.nonzero(bx)[0]]; ok, h = S.verify(L, Z, cap); assert ok
            print("HIT", name, "size", len(Z), h, f"{time.time()-t0:.1f}s tries {tries}", Z, flush=True); break
    print(json.dumps(dict(plane=name, cap=cap, seed=seed, tries=tries, steps=tot, seconds=round(time.time() - t0, 1), best_violated_lines=dict(sorted(hist.items())))), flush=True)
