"""Find further planes of order 16 by derivation from the translation planes and their duals.

A derivation set is 5 points D on a line l such that any two affine points whose join meets D lie in an
order-4 subplane containing D. Those subplanes then replace the lines through D.
python derive.py SECONDS [SOURCE PLANES...]. Adds to more_planes.json. Planes are told apart by the Fano share and by point and line orbit lengths.
"""
import collections, itertools, json, os, sys, time
import numpy as np
from numba import njit
import planes as P, search as S
SUBS = np.array(list(itertools.combinations(range(17), 5)))

@njit
def baer(J, M, D, a, b, out):
    """Affine points of the subplane through D, a, b (ab meets D[k0]); returns the count, 16 if it works."""
    ab = J[a, b]; k0 = -1
    for k in range(5):
        if J[a, D[k]] == ab: k0 = k
    if k0 < 0: return 0
    out[0] = a; out[1] = b; n = 2
    for i in range(5):
        for j in range(5):
            if i != j and i != k0 and j != k0: out[n] = M[J[a, D[i]], J[b, D[j]]]; n += 1
    # the last two points lie on ab: join two found points toward D
    for x in range(2, 14):
        for k in range(5):
            if k == k0: continue
            p = M[J[out[x], D[k]], ab]; new = True
            for y in range(n):
                if out[y] == p: new = False
            if new:
                if n == 16: return 99
                out[n] = p; n += 1
    if n != 16: return n
    for x in range(16):
        for y in range(x):
            l = J[out[x], out[y]]; ok = False
            for k in range(5):
                if J[out[x], D[k]] == l: ok = True
            if not ok: return 99
    return 16

@njit
def derivable(J, M, aff, D):
    out = np.zeros(64, np.int64); a = aff[0]
    for t in range(len(aff)):                      # all partners of one point, then of random points
        b = aff[t]
        if b == a: continue
        hit = False
        for k in range(5):
            if J[a, D[k]] == J[a, b]: hit = True
        if hit and baer(J, M, D, a, b, out) != 16: return False
    return True

def derive(L, J, M, l, D):
    aff = np.array([p for p in range(273) if p not in set(L[l])]); out = np.zeros(64, np.int64); blocks = set()
    for a in aff:
        for d in D:
            for b in L[J[a, d]]:
                if b != a and b != d:
                    if baer(J, M, D, a, b, out) != 16: return None
                    blocks.add(tuple(sorted(int(x) for x in out[:16])))
    if len(blocks) != 80: return None
    blocks = [frozenset(b) for b in blocks]; new = []; free = set(blocks); pts = list(map(int, D)); k = 0
    while free:                                    # parallel classes of the new lines
        b0 = next(iter(free)); cl = [b for b in free if b == b0 or not b & b0]
        if len(cl) != 16: return None
        new += [sorted(b) + [pts[k]] for b in cl]; k += 1; free -= set(cl)
    drop = {int(J[a, d]) for a in aff for d in D}
    N = np.array([sorted(r) for i, r in enumerate(L.tolist()) if i not in drop] + [sorted(r) for r in new], dtype=np.int32)
    P.check_plane(N); return N

def ident(L, seed=3):
    J, M = P.tables(L); f = P.fano(J, M, 3_000_000, 1); A, t = S.find_autos(J, M, L, 20, 80_000_000, seed)
    orb = S.orbits(A, 273); LI = {tuple(sorted(l)): i for i, l in enumerate(L.tolist())}
    lo = S.orbits([[LI[tuple(sorted(g[l]))] for l in L] for g in A], 273)
    return f, tuple(sorted(np.bincount(orb).tolist())), tuple(sorted(np.bincount(lo).tolist())), lo, len(A), A, round(273 * 272 * 57600 * len(A) / t)

if __name__ == "__main__":
    t0 = time.time(); budget = float(sys.argv[1]); known = []; more = {}; queue = []
    def add(name, L):
        if P.fano(*P.tables(L), 100_000, 1) > 0.999: return "T0"     # Desarguesian: ident would never finish
        f, po, li, lo, na, A, size = ident(L)
        for k in known:
            if abs(k[1] - f) < 0.0012 and k[2:4] == (po, li): return k[0]
        name = name or f"D{len(more)}"; known.append((name, f, po, li)); queue.append((name, L, lo, A))
        print(f"{time.time()-t0:4.0f}s NEW {name} fano {f:.5f} group ~{size} ({na}) points {po} lines {li}", flush=True); return name
    for i in range(1, 8):
        for d in ("", "d"): add(f"{d}T{i}", S.load(f"{d}T{i}"))
    if os.path.exists(os.path.join(S.HERE, "more_planes.json")):      # planes found by an earlier run
        more = json.load(open(os.path.join(S.HERE, "more_planes.json")))
        for k, v in more.items(): add(k, np.array(v["lines"], dtype=np.int32))
    if len(sys.argv) > 2: queue = [q for q in queue if q[0] in sys.argv[2:]]      # derive only from these
    while queue and time.time() - t0 < budget:
        name, L, lo, A = queue.pop(0); J, M = P.tables(L); res = collections.Counter()
        for o in range(lo.max() + 1):
            l = int(np.nonzero(lo == o)[0][0]); aff = np.array([p for p in range(273) if p not in set(L[l])]); seen = set()
            for s in SUBS:
                D = L[l][s].astype(np.int64)
                if not derivable(J, M, aff, D): continue
                key = tuple(sorted(D.tolist()))
                if key in seen: continue
                stack = [key]; seen.add(key)           # one derivation set per class under the symmetries found
                while stack:
                    k = stack.pop()
                    for g in A:
                        h = tuple(sorted(int(g[p]) for p in k))
                        if h not in seen: seen.add(h); stack.append(h)
                N = derive(L, J, M, l, D)
                if N is None: continue
                base = f"D{sum(k[0] != 'd' for k in more)}"
                for d, X in (("", N), ("d", P.dual(N))):
                    before = len(known); got = add(d + base, X)
                    if len(known) > before:
                        more[got] = dict(source=f"derived from {name}", lines=X.tolist())
                        json.dump(more, open(os.path.join(S.HERE, "more_planes.json"), "w"))
                    res[got] += 1
        print("  from", name, dict(res), flush=True)
    print("planes in all, without the Desarguesian:", len(known), "unprocessed", len(queue), flush=True)
