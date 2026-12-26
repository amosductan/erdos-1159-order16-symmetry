"""Translation planes of order 16, built from scratch as spreads of GF(2)^8 (no downloaded tables).

A spread is 17 four-dimensional subspaces of GF(2)^8 meeting pairwise in 0. Points: 256 vectors,
then 17 points at infinity. Lines: cosets of each component plus its infinite point, then infinity.
New spreads come from known ones by derivation (swap 5 components for 5 others on the same vectors).
Each plane is identified by its share of quadrangles whose diagonal points are collinear.
"""
import itertools, json, os, random
import numpy as np
from numba import njit

def gmul(a, b):                       # GF(16), x^4 = x + 1
    r = 0
    for i in range(4):
        if b >> i & 1: r ^= a << i
    for i in (6, 5, 4):
        if r >> i & 1: r ^= 0b10011 << (i - 4)
    return r
W = next(x for x in range(2, 16) if gmul(x, gmul(x, x)) == 1)
F4 = [0, 1, W, gmul(W, W)]
IDX = {x: i for i, x in enumerate(F4)}
def m4(a, b): return IDX[gmul(F4[a], F4[b])]      # GF(4) on 0..3, addition is xor

def knuth(kind):
    """Elements a + lam b, a, b in GF(4), coded a + 4b."""
    def mul(x, y):
        a, b, c, d = x & 3, x >> 2, y & 3, y >> 2
        b2, a2 = m4(b, b), m4(a, a)
        if kind == "V": p, q = m4(a, c) ^ m4(b2, d), m4(b, c) ^ m4(a2, d) ^ m4(b2, m4(d, d))
        else:           p, q = m4(a, c) ^ m4(2, m4(b2, d)), m4(b, c) ^ m4(a2, d)
        return p + 4 * q
    return mul

def spread_from_mul(mul):
    S = [frozenset(x | mul(x, m) << 4 for x in range(16)) for m in range(16)]
    return S + [frozenset(y << 4 for y in range(16))]

def is_spread(S):
    return (len(S) == 17 and all(len(c) == 16 and all(a ^ b in c for a in c for b in c) for c in S)
            and set().union(*S) == set(range(256)))

def span(vs):
    s = {0}
    for v in vs:
        if v not in s: s |= {x ^ v for x in s}
    return frozenset(s)

def derivations(S):
    """All ways to replace 5 components by 5 other subspaces covering the same vectors."""
    comp = {v: i for i, c in enumerate(S) for v in c if v}
    sub2 = [list({span((a, b)) for a in c for b in c if 0 < a < b}) for c in S]
    found = {}
    for i, j in itertools.combinations(range(17), 2):
        for A in sub2[i]:
            for B in sub2[j]:
                hit = {}
                U = {a ^ b for a in A for b in B}
                for v in U:
                    if v: hit[comp[v]] = hit.get(comp[v], 0) + 1
                if len(hit) == 5: found.setdefault(frozenset(hit), set()).add(frozenset(U))
    for net, Us in found.items():
        need = set().union(*(S[k] for k in net)) - {0}
        def rec(left, chosen):
            if not left: yield list(chosen); return
            v = min(left)
            for U in Us:
                if v in U and U - {0} <= left:
                    yield from rec(left - U, chosen + [U])
        for new in rec(need, []):
            yield [c for k, c in enumerate(S) if k not in net] + new

def lines_of(S):
    L = []
    for i, c in enumerate(S):
        seen = set()
        for v in range(256):
            if v not in seen:
                co = [v ^ x for x in c]; seen.update(co); L.append(sorted(co) + [256 + i])
    return np.array(L + [list(range(256, 273))], dtype=np.int32)

def pg2(q):
    """PG(2,q), q prime."""
    P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    return np.array([[i for i, p in enumerate(P) if sum(x * y for x, y in zip(l, p)) % q == 0] for l in P], dtype=np.int32)

def dual(L):
    D = [[] for _ in range(len(L))]
    for i, l in enumerate(L):
        for p in l: D[p].append(i)
    return np.array(D, dtype=np.int32)

def check_plane(L):
    n = len(L); M = np.zeros((n, n), dtype=np.int64)
    for i, l in enumerate(L): M[i, l] = 1
    k = L.shape[1]
    assert n == k * k - k + 1 and all(len(set(l)) == k for l in L.tolist())
    assert ((M @ M.T) == np.ones((n, n)) + (k - 1) * np.eye(n)).all() and ((M.T @ M) == np.ones((n, n)) + (k - 1) * np.eye(n)).all()

def tables(L):
    """join[p,q] = line through p and q; meet[l,m] = common point."""
    def t(L):
        J = np.full((len(L), len(L)), -1, dtype=np.int32)
        for i, l in enumerate(L):
            for a in l: J[a, l] = i
        np.fill_diagonal(J, -1); return J
    return t(L), t(dual(L))

@njit
def fano(J, M, T, seed):
    np.random.seed(seed); n = len(J); hit = tot = 0
    while tot < T:
        a, b, c, d = np.random.randint(0, n, 4)
        if a == b or a == c or a == d or b == c or b == d or c == d: continue
        ab, ac, bc = J[a, b], J[a, c], J[b, c]
        if ab == ac or J[a, d] == ab or J[a, d] == ac or J[b, d] == bc: continue
        tot += 1
        x, y, z = M[ab, J[c, d]], M[ac, J[b, d]], M[J[a, d], bc]
        hit += J[x, y] == J[x, z]
    return hit / tot

if __name__ == "__main__":
    base = {"desarg": gmul, "knuthV": knuth("V"), "knuthW": knuth("W")}
    out, queue = {}, []
    def add(S, src):
        assert is_spread(S), src
        L = lines_of(S); f = fano(*tables(L), 3_000_000, 1)
        for k, v in out.items():
            if abs(v["fano"] - f) < 0.0012: return
        check_plane(L); name = f"T{len(out)}"
        out[name] = {"fano": round(f, 5), "source": src, "spread": [sorted(c) for c in S]}
        queue.append((name, S)); print(name, round(f, 5), src, flush=True)
    for k, m in base.items(): add(spread_from_mul(m), k)
    rng = random.Random(1)
    while queue:
        name, S = queue.pop(0)
        D = list(derivations(S)); rng.shuffle(D); print(" ", name, "derivations:", len(D), flush=True)
        for d in D[:60]: add(d, "derived from " + name)
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "spreads.json"), "w"))
