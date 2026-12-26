"""Search a plane for a point set meeting every line 1 to CAP times.

python search.py PLANE SECONDS SEED [CAP]   PLANE: T0..T7, dT0..dT7 (duals), or pgQ (Q prime)

Finds random symmetries of the plane, takes the group made by one or two of them, and anneals over
unions of its point orbits. A miss proves nothing. Every hit is recounted on the raw line table.
"""
import collections, json, os, sys, time
import numpy as np
from numba import njit
import planes as P
HERE = os.path.dirname(os.path.abspath(__file__))

def load(name):
    if name.startswith("pg"): return P.pg2(int(name[2:]))
    if "D" in name: L = np.array(json.load(open(os.path.join(HERE, "more_planes.json")))[name]["lines"], dtype=np.int32); P.check_plane(L); return L
    S = json.load(open(os.path.join(HERE, "spreads.json")))[name.lstrip("d")]["spread"]
    L = P.lines_of([frozenset(c) for c in S]); L = P.dual(L) if name[0] == "d" else L
    P.check_plane(L); return L

@njit
def close(J, M, quad, order, src):
    """Close a quadrangle under join/meet. order[i] = i-th point, src = the four points making it."""
    n = len(J); have = np.zeros(n, np.bool_); k = 4
    for i in range(4): order[i] = quad[i]; have[quad[i]] = True
    lines = np.zeros(n, np.bool_); la = np.zeros((n, 3), np.int64); nl = 0; i = 0
    while i < k and k < n:
        for j in range(i):
            l = J[order[i], order[j]]
            if lines[l]: continue
            lines[l] = True
            for t in range(nl):
                p = M[l, la[t, 0]]
                if not have[p]:
                    have[p] = True; order[k] = p
                    src[k, 0], src[k, 1], src[k, 2], src[k, 3] = i, j, la[t, 1], la[t, 2]; k += 1
            la[nl, 0], la[nl, 1], la[nl, 2] = l, i, j; nl += 1
        i += 1
    return k

@njit
def quadrangle(J):
    n = len(J)
    while True:
        a, b, c, d = np.random.randint(0, n, 4)
        if a == b or a == c or a == d or b == c or b == d or c == d: continue
        if J[a, b] == J[a, c] or J[a, d] == J[a, b] or J[a, d] == J[a, c] or J[b, d] == J[b, c]: continue
        return np.array([a, b, c, d])

@njit
def find_autos(J, M, L, want, tries, seed):
    np.random.seed(seed); n = len(J)
    order = np.zeros(n, np.int64); src = np.zeros((n, 4), np.int64)
    while close(J, M, quadrangle(J), order, src) < n: pass
    out = np.zeros((want, n), np.int64); got = 0; im = np.zeros(n, np.int64); used = np.zeros(n, np.int64); t = 0
    while got < want and t < tries:
        t += 1; q = quadrangle(J); ok = True
        for i in range(4): im[i] = q[i]; used[q[i]] = t
        for k in range(4, n):
            l, m = J[im[src[k, 0]], im[src[k, 1]]], J[im[src[k, 2]], im[src[k, 3]]]
            if l == m: ok = False; break
            p = M[l, m]
            if used[p] == t: ok = False; break
            used[p] = t; im[k] = p
            for r in range(2):                      # sample collinearity with earlier points
                a, b = np.random.randint(0, k), np.random.randint(0, k)
                if a != b and (J[order[a], order[b]] == J[order[a], order[k]]) != (J[im[a], im[b]] == J[im[a], p]): ok = False
            if not ok: break
        if not ok: continue
        for k in range(n): out[got, order[k]] = im[k]
        for l in range(n):
            t0 = J[out[got, L[l, 0]], out[got, L[l, 1]]]
            for x in range(2, L.shape[1]):
                if J[out[got, L[l, 0]], out[got, L[l, x]]] != t0: ok = False
        if ok: got += 1
    return out[:got], t

def orbits(gens, n):
    p = list(range(n))
    def f(x):
        while p[x] != x: p[x] = p[p[x]]; x = p[x]
        return x
    for g in gens:
        for i in range(n): p[f(i)] = f(int(g[i]))
    ids = {}; return np.array([ids.setdefault(f(i), len(ids)) for i in range(n)])

@njit
def anneal(A, w, ptr, idx, cap, steps, T0, T1, dens, seed):
    np.random.seed(seed); nl, m = A.shape; x = np.random.random(m) < dens
    c = np.zeros(nl, np.int64)
    for o in range(m):
        if x[o]: c += A[:, o]
    cost = 0; best = 1 << 40; bx = x.copy()
    for l in range(nl): v = max(1 - c[l], c[l] - cap, 0); cost += w[l] * v * v
    lam = np.log(T1 / T0)
    for s in range(steps):
        T = T0 * np.exp(lam * s / steps)
        a = np.random.randint(m); b = -1
        if np.random.random() < 0.6:                 # swap an orbit in for one out
            b = np.random.randint(m)
            if x[a] == x[b]: b = -1
        d = 0
        for r in range(2):
            o = a if r == 0 else b
            if o < 0: continue
            sg = -1 if x[o] else 1
            for e in range(ptr[o], ptr[o + 1]):
                l = idx[e]; v = max(1 - c[l], c[l] - cap, 0); c[l] += sg * A[l, o]
                u = max(1 - c[l], c[l] - cap, 0); d += w[l] * (u * u - v * v)
            x[o] = not x[o]
        if d <= 0 or np.random.random() < np.exp(-d / T):
            cost += d
            if cost < best: best = cost; bx = x.copy()
            if cost == 0: return 0, x
        else:
            for r in range(2):
                o = a if r == 0 else b
                if o < 0: continue
                sg = -1 if x[o] else 1
                for e in range(ptr[o], ptr[o + 1]): c[idx[e]] += sg * A[idx[e], o]
                x[o] = not x[o]
    return best, bx

def reduce(L, inc, orb):
    m = orb.max() + 1; R = np.zeros((len(L), m), np.int64)
    np.add.at(R.T, orb, inc.T)
    rows, w = np.unique(R, axis=0, return_counts=True)
    ptr, idx = [0], []
    for o in range(m): idx += np.nonzero(rows[:, o])[0].tolist(); ptr.append(len(idx))
    keep = [o for o in range(m) if rows[:, o].max() <= CAP]
    return rows, w, np.array(ptr), np.array(idx), keep

def verify(L, S, cap):
    c = collections.Counter(len(set(S) & set(l)) for l in L.tolist())
    return min(c) >= 1 and max(c) <= cap, dict(sorted(c.items()))

if __name__ == "__main__":
    name, secs, seed = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); CAP = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    if os.name == "nt":
        import ctypes; k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
    if name in ("T0", "dT0"): sys.exit("T0 is Desarguesian: no quadrangle generates it, so find_autos cannot run (cap 4 is known)")
    rng = np.random.default_rng(seed); L = load(name); n = len(L); J, M = P.tables(L)
    inc = np.zeros((n, n), np.int64)
    for i, l in enumerate(L): inc[i, l] = 1
    A, t = find_autos(J, M, L, 300, 40_000_000, seed)
    q = L.shape[1] - 1; quads = n * (n - 1) * q * q * (q - 1) ** 2
    print(name, "symmetries", len(A), "group order ~", round(quads * len(A) / t), flush=True)
    t0 = time.time(); best = {}; runs = 0; seen = set(); pool = []
    while time.time() - t0 < secs:
        if pool and rng.random() < 0.6:              # go back to a promising group, longer run
            cost0, orb, R, w, ptr, idx, keep = pool[int(rng.integers(0, min(len(pool), 6)))]; m = orb.max() + 1; mult = 4
        else:
            mult = 1; cost0 = None
            g = [A[i] for i in rng.integers(0, len(A), rng.integers(1, 3))]
            k = int(rng.integers(1, 9)); h = g[0]
            for _ in range(k - 1): h = g[0][h]           # random power, for small orders
            g[0] = h; orb = orbits(g, n); m = orb.max() + 1
            if not 8 <= m <= 150: continue
            R, w, ptr, idx, keep = reduce(L, inc, orb)
            if len(keep) < 5: continue
            if len(keep) < m:
                relabel = np.full(m, -1); relabel[keep] = range(len(keep)); R = R[:, keep]
                ptr2, idx2 = [0], []
                for o in range(len(keep)): idx2 += np.nonzero(R[:, o])[0].tolist(); ptr2.append(len(idx2))
                ptr, idx = np.array(ptr2), np.array(idx2)
            if (R.sum(axis=1) == 0).any(): continue
            seen.add(tuple(sorted(np.bincount(orb))))
        runs += 1
        c, x = anneal(R, w, ptr, idx, CAP, mult * (20000 * len(keep) if len(keep) > 40 else 200000), 6.0, 0.4, rng.uniform(.09, .16), int(rng.integers(1 << 30)))
        best[m] = min(best.get(m, 1 << 40), c)
        if cost0 is None or c < cost0:
            pool.append((int(c), orb, R, w, ptr, idx, keep)); pool.sort(key=lambda z: z[0]); del pool[30:]
        if c == 0:
            S = [p for p in range(n) if orb[p] in {keep[o] for o in range(len(keep)) if x[o]}]
            ok, hist = verify(L, S, CAP); assert ok
            print("HIT", name, "size", len(S), "lines", hist, "orbits", m, f"{time.time()-t0:.0f}s", S, flush=True); break
    else:
        lo = [(int(a), int(b)) for a, b in sorted(best.items(), key=lambda z: z[1])[:6]]
        print("miss", name, "runs", runs, "orbit types", len(seen), "lowest penalties (orbits: penalty)", lo, flush=True)
