"""Settle each symmetry type exactly with CaDiCaL (the copy that ships with Lean).

python exact.py PLANE LIMIT_SECONDS WORKERS [CAP] [MODE]
MODE cyc (default): one group per class of cyclic symmetry groups. MODE two: groups made by two random elements of order 2, 3 or 4
(25 orbits or more; a sample, not a complete list).
For each group: SAT = an explicit set, recounted; UNSAT = no set with that symmetry; ? = ran out of time.
A quick look only: types are sampled and told apart by a fingerprint that can merge different ones. For complete
coverage use classes.py and sweep.py.
"""
import collections, concurrent.futures as F, glob, hashlib, os, subprocess, sys, tempfile
import numpy as np
import planes as P, search as S
CAD = sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/*4.36.0*/bin/cadical.exe")))[0]

def cnf(R, cap):
    """Variables 1..m choose orbits; each row's weighted sum lies in 1..cap (sequential counter)."""
    m = R.shape[1]; nv = m; C = []
    for o in range(m):
        if R[:, o].max() > cap: C.append([-(o + 1)])
    for row in np.unique(R, axis=0):
        it = [(o + 1, int(row[o])) for o in range(m) if 0 < row[o] <= cap]
        C.append([v for v, _ in it])
        if sum(a for _, a in it) <= cap: continue
        prev = None
        for v, a in it:
            cur = list(range(nv + 1, nv + cap + 1)); nv += cap     # cur[j]: partial sum >= j+1
            for j in range(a): C.append([-v, cur[j]])
            if prev:
                for j in range(cap):
                    C.append([-prev[j], cur[j]])
                    if j + a < cap: C.append([-prev[j], -v, cur[j + a]])
                    else: C.append([-prev[j], -v])
            prev = cur
    return nv, C

def solve(R, cap, limit, seed=0):
    nv, C = cnf(R, cap)
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "a.cnf")
        with open(f, "w") as h: h.write(f"p cnf {nv} {len(C)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in C))
        try: r = subprocess.run([CAD, "-q", f"--seed={seed}", f], capture_output=True, text=True, timeout=limit, creationflags=0x4000)
        except subprocess.TimeoutExpired: return "?", None          # run() has killed the solver
    if r.returncode == 20: return "UNSAT", None
    if r.returncode != 10: raise RuntimeError(f"cadical exit {r.returncode}: {r.stderr[:200]}")
    lits = {int(t) for l in r.stdout.splitlines() if l.startswith("v") for t in l.split()[1:]}
    return "SAT", [o for o in range(R.shape[1]) if o + 1 in lits]

def reduced(L, orb):
    m = orb.max() + 1; R = np.zeros((len(L), m), np.int64)
    for i, l in enumerate(L): np.add.at(R[i], orb[l], 1)
    return R

def mix(x):
    x = np.asarray(x).astype(np.uint64) + np.uint64(0x9E3779B97F4A7C15)
    x = (x ^ (x >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
    x = (x ^ (x >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
    return x ^ (x >> np.uint64(31))

def key(R, orb):
    """Same for conjugate groups. Marks each orbit in turn, refines colours, and hashes all the outcomes.
    It can still merge different classes, so sweep.py takes its types from classes.json instead."""
    U, w = np.unique(R, axis=0, return_counts=True); m = U.shape[1]
    c = mix(np.bincount(orb)) + mix(np.eye(m, dtype=np.int64) + 77)      # one row per marked orbit
    r = np.tile(mix(w), (m, 1)); H = np.where(U > 0, mix(U + 1000), np.uint64(0))
    for _ in range(4):
        r = mix(r * np.uint64(3) + mix(c) @ H.T)
        c = mix(c * np.uint64(5) + mix(r) @ H)
    per = np.sort(mix(np.sort(c, axis=1) * mix(np.arange(m))).sum(axis=1) + mix(np.sort(r, axis=1) * mix(np.arange(len(U)))).sum(axis=1))
    return hashlib.md5(per.tobytes()).hexdigest()[:12]

def order(g):
    h, k = g, 1
    while (h != np.arange(len(g))).any(): h = g[h]; k += 1
    return k

def groups(L, mode, seed=1, want=150, products=3000):
    J, M = P.tables(L); A, _ = S.find_autos(J, M, L, want, 60_000_000, seed); out = {}
    rng = np.random.default_rng(seed); A = list(A); seen = set()
    for _ in range(products):                        # random products reach the rarer classes cheaply
        A.append(A[rng.integers(len(A))][A[rng.integers(len(A))]])
    if mode == "cyc": gens = ([g] for g in A)
    else:                                            # pairs of elements of order 2, 3 or 4
        low = []
        for g in A:
            k = order(g)
            for d in (2, 3, 4):
                if k % d == 0:
                    h = np.arange(len(L))
                    for _ in range(k // d): h = g[h]
                    low.append(h)
        gens = ([low[i], low[j]] for i, j in rng.integers(0, len(low), (4000, 2)))
    for gs in gens:
        cands = []
        if mode == "cyc":
            k = order(gs[0])
            for d in range(1, k):
                if k % d == 0:
                    h = np.arange(len(L))
                    for _ in range(d): h = gs[0][h]
                    cands.append((f"C{k // d}", [h]))
        else: cands = [("2gen", gs)]
        for tag, g in cands:
            orb = S.orbits(g, len(L))
            if orb.max() + 1 < (6 if mode == "cyc" else 25): continue
            if orb.tobytes() in seen: continue
            seen.add(orb.tobytes()); R = reduced(L, orb); k = key(R, orb)
            if k not in out: out[k] = (tag, orb, R)
    out = sorted(out.values(), key=lambda z: z[1].max())
    if mode == "two": out = [z for z in out if z[1].max() + 1 <= 90][::-1][:45]
    return out

if __name__ == "__main__":
    name, limit, workers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    cap = int(sys.argv[4]) if len(sys.argv) > 4 else 4; mode = sys.argv[5] if len(sys.argv) > 5 else "cyc"
    L = S.load(name); G = groups(L, mode); n = len(L)
    def job(z):
        tag, orb, R = z; r, x = solve(R, cap, limit)
        if x is not None:
            Z = [p for p in range(n) if orb[p] in set(x)]; ok, h = S.verify(L, Z, cap); assert ok
            print("HIT", name, tag, "orbits", orb.max() + 1, "size", len(Z), "lines", h, Z, flush=True)
        return tag, int(orb.max() + 1), int((np.bincount(orb) == 1).sum()), r
    with F.ThreadPoolExecutor(workers) as ex: res = list(ex.map(job, G))
    print(name, mode, "classes", len(res), dict(collections.Counter(r[3] for r in res)))
    print("  (group, orbits, fixed points): ", " ".join(f"{a}/{b}/{c}:{r}" for a, b, c, r in res if mode == "cyc" or r != "UNSAT"))
