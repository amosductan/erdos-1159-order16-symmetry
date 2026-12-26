"""Exact list of cyclic symmetry types for the planes built here and their duals.

The collineation group is (translations) x| G0, G0 = the linear maps of GF(2)^8 permuting the spread.
G0 is computed in full; cyclic subgroups are then listed up to conjugacy with no hashing or sampling.
Method taken from an independent re-check of 2026-12-25. Writes classes.json: for each plane,
[order, point permutation] per class (permutations of the original plane's points).
D planes: random symmetries are closed into the full group (check its order against the public table), then split
by conjugation. python classes.py T1 D1 ...
"""
import json, os, sys, time
from math import gcd
import numpy as np
from numba import njit
import planes as P, search as S

def bases():
    out = []
    def rec(im, s):
        if len(im) == 4: out.append(im); return
        for v in range(1, 16):
            if v not in s: rec(im + [v], s | {x ^ v for x in s})
    rec([], {0}); return np.array(out)

@njit
def stabiliser(vec, comp, GL):
    """All linear g with spread -> spread: choose images of components 0, 1, 2 and the map on component 0."""
    phi = np.zeros((17, 17, 17, 16), np.int64)          # x in comp i, partner y in comp j with x+y in comp k
    for i in range(17):
        for j in range(17):
            if i != j:
                for x in range(1, 16):
                    for y in range(1, 16): phi[i, j, comp[vec[i, x] ^ vec[j, y]], x] = y
    sx = np.zeros(256, np.int64); sy = np.zeros(256, np.int64); back = np.zeros(16, np.int64); out = []
    for x in range(16):
        back[phi[0, 1, 2, x]] = x
        for y in range(16): sx[vec[0, x] ^ vec[1, y]] = x; sy[vec[0, x] ^ vec[1, y]] = y
    for q in range(len(GL)):
        g = np.zeros(16, np.int64)
        for x in range(16):
            for b in range(4):
                if x >> b & 1: g[x] ^= GL[q, b]
        for i in range(17):
            for j in range(17):
                if i == j: continue
                for k in range(17):
                    if k == i or k == j: continue
                    ok = True
                    for c in range(3, 17):
                        t = -1
                        for b in range(4):
                            v = vec[c, 1 << b]; w = comp[vec[i, g[sx[v]]] ^ vec[j, phi[i, j, k, g[back[sy[v]]]]]]
                            if t < 0: t = w
                            elif w != t: ok = False; break
                        if not ok: break
                    if ok:
                        im = np.zeros(256, np.int64)
                        for v in range(256): im[v] = vec[i, g[sx[v]]] ^ vec[j, phi[i, j, k, g[back[sy[v]]]]]
                        out.append(im)
    return out

def order(g):
    h, k = g, 1
    while (h != np.arange(len(g))).any(): h = g[h]; k += 1
    return k

def complement(name):
    """G0 as permutations of all 273 points."""
    Sp = json.load(open(os.path.join(S.HERE, "spreads.json")))[name]["spread"]; comp = np.full(256, -1); vec = np.zeros((17, 16), np.int64)
    for i, c in enumerate(Sp):
        b, s = [], {0}
        for v in c:
            if v not in s: b.append(v); s |= {x ^ v for x in s}
        for x in range(16):
            for k in range(4):
                if x >> k & 1: vec[i, x] ^= b[k]
        comp[c] = i
    G = np.array(stabiliser(vec, comp, bases()))
    pts = np.concatenate([G, 256 + comp[G[:, vec[:, 1]]]], axis=1)
    return pts

def cyclic_classes(name):
    pts = complement(name); N = len(pts); inv = np.argsort(pts, axis=1); idx = {g.tobytes(): i for i, g in enumerate(pts)}
    seen = np.full((256, N), -1); elems = []               # element (t, i) is v -> g_i(v) + t
    for i in range(N):
        if (seen[:, i] >= 0).all(): continue
        conj = [idx[pts[a][pts[i][inv[a]]].tobytes()] for a in range(N)]; im = np.unique(np.arange(256) ^ pts[i][:256])
        for t in range(256):
            if seen[t, i] >= 0: continue
            for a in range(N): seen[pts[a][t ^ im], conj[a]] = len(elems)
            elems.append((t, i))
    def perm(t, i): return np.concatenate([np.arange(256) ^ t, np.arange(256, 273)])[pts[i]]
    done, out = set(), []
    for c, (t, i) in enumerate(elems):
        if c in done: continue
        g = perm(t, i); k = order(g); h = g
        if k == 1: continue
        for e in range(1, k):
            if gcd(e, k) == 1: done.add(int(seen[h[0], idx[np.concatenate([h[:256] ^ h[0], h[256:]]).tobytes()]]))
            h = g[h]
        out.append((k, g.tolist()))
    return N * 256, out

def full_group(L, seed=5, parts=False):
    """All symmetries of a plane with a small group, by closing random ones."""
    J, M = P.tables(L); A, _ = S.find_autos(J, M, L, 12, 400_000_000, seed); gens = [g.astype(np.int16) for g in A]
    els = [np.arange(len(L), dtype=np.int16)]; idx = {els[0].tobytes(): 0}; i = 0
    while i < len(els):
        for g in gens:
            h = g[els[i]]
            if h.tobytes() not in idx: idx[h.tobytes()] = len(els); els.append(h)
        i += 1
    return (els, idx, gens) if parts else [e.astype(np.int64) for e in els]

def closed_classes(L):
    """Split the full group by conjugation."""
    els, idx, gens = full_group(L, parts=True); N = len(els); lab = np.full(N, -1); reps = []          # conjugacy classes, by walking with the generators
    pairs = [(g, np.argsort(g)) for g in gens]
    for a in range(N):
        if lab[a] >= 0: continue
        lab[a] = len(reps); reps.append(a); stack = [a]
        while stack:
            x = els[stack.pop()]
            for g, gi in pairs:
                j = idx[g[x[gi]].astype(np.int16).tobytes()]
                if lab[j] < 0: lab[j] = lab[a]; stack.append(j)
    done, out = set(), []
    for c, a in enumerate(reps):
        if c in done: continue
        g = els[a]; k = order(g); h = g
        if k == 1: continue
        for e in range(1, k):
            if gcd(e, k) == 1: done.add(int(lab[idx[h.tobytes()]]))
            h = g[h]
        out.append((k, g.tolist()))
    return N, out

if __name__ == "__main__":
    f = os.path.join(S.HERE, "classes.json"); D = json.load(open(f)) if os.path.exists(f) else {}
    for name in sys.argv[1:]:
        t = time.time(); L = S.load(name); n, C = closed_classes(L) if "D" in name else cyclic_classes(name); LI = {tuple(sorted(l)) for l in L.tolist()}
        for k, g in C: assert all(tuple(sorted(g[p] for p in l)) in LI for l in L.tolist())
        D[name] = C; big = sum(S.orbits([g], 273).max() + 1 >= 6 for k, g in C)
        print(name, "group", n, "cyclic classes", len(C), "with 6+ orbits", big, round(time.time() - t), "s", flush=True)
    json.dump(D, open(f, "w"))
