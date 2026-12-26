"""Split an order-3 symmetry type into cases that the solver can finish.

Unknowns: which point orbits are in the set. Rule: every line orbit is met 1 to 4 times.
Two kinds of branching, both covering every possibility:
 1. By leftover symmetry. H = maps of the plane that normalise the order-3 group and fix the choices so far. For one
    H-orbit O of undecided unknowns: either some unknown in O is in (then, moving by H, the first one is), or all are out.
 2. By look-ahead, once H is trivial: one unknown in or out, picked for the most forced consequences.
Forced consequences are filled in at each step (propagate).
"""
import json, os
import numpy as np
from numba import njit
import classes as K, exact as E, planes as P, search as S, sweep as W

@njit
def propagate(U, x):
    """x: -1 undecided, 0 out, 1 in. Fills forced values in place. False if some line can't end up in 1..4."""
    n, m = U.shape; again = True
    while again:
        again = False
        for i in range(n):
            c = 0; free = 0; last = -1
            for o in range(m):
                a = U[i, o]
                if a:
                    if x[o] == 1: c += a
                    elif x[o] < 0: free += 1; last = o
            if c > 4 or (c == 0 and free == 0): return False
            if free == 0: continue
            for o in range(m):
                if U[i, o] and x[o] < 0 and c + U[i, o] > 4: x[o] = 0; again = True; free -= 1
            if c == 0:
                if free == 0: return False
                if free == 1:
                    for o in range(m):
                        if U[i, o] and x[o] < 0: x[o] = 1; again = True
    return True

@njit
def lookahead(U, x):
    """(unknown to branch on, -1 if contradiction). Unknowns with one impossible side are set on the way."""
    m = len(x); changed = True; pick = 0
    while changed:
        changed = False; best = -1.0; pick = -2
        for o in range(m):
            if x[o] >= 0: continue
            y = x.copy(); y[o] = 1; a = propagate(U, y); z = x.copy(); z[o] = 0; b = propagate(U, z)
            if not a and not b: return -1
            if not a: x[:] = z; changed = True; continue
            if not b: x[:] = y; changed = True; continue
            p = (y >= 0).sum() - (x >= 0).sum(); q = (z >= 0).sum() - (x >= 0).sum(); v = p * q * 1.0 + p + q
            if v > best: best = v; pick = o
    return pick

def normaliser(name, c):
    """Point permutations of the plane itself (not its dual) sending the group of type #c to itself."""
    base = name.lstrip("d"); g = np.array(json.load(open(os.path.join(S.HERE, "classes.json")))[base][c][1]); g2 = g[g]
    if "D" in base:
        return [h for h in K.full_group(S.load(base)) if ((h[g] == g[h]).all() or (h[g] == g2[h]).all())]
    G = K.complement(base); out = []; T = np.arange(256)
    for a in G:                                            # h = translation by t after the linear map a
        for k in (g, g2):                                  # want h g = k h
            lhs = a[g]; aff = np.arange(256)
            # h(g(v)) = a(g(v)) + t ; k(h(v)) = k(a(v) + t). Compare at v = 0 first, then in full.
            for t in T[(lhs[0] ^ T) == k[a[0] ^ T]]:
                h = a.copy(); h[:256] ^= t
                if (h[g] == k[h]).all(): out.append(h)
    return out

def setup(name, c):
    """Reduced matrix (distinct rows) and the leftover symmetry as permutations of the unknowns."""
    L = S.load(name); _, tag, orb, R, _ = W.types(name, L)[c]; assert tag == "C3"
    H = normaliser(name, c)
    if name[0] == "d":
        T = S.load(name[1:]); LI = {tuple(sorted(l)): i for i, l in enumerate(T.tolist())}
        H = [np.array([LI[tuple(sorted(h[l]))] for l in T]) for h in H]
    m = R.shape[1]; first = np.array([np.nonzero(orb == o)[0][0] for o in range(m)])
    Q = np.unique(np.array([orb[h[first]] for h in H]), axis=0); U = np.unique(R, axis=0)
    key = {r.tobytes() for r in U}
    for q in Q:                                            # each must permute the rows
        V = np.empty_like(U); V[:, q] = U; assert all(v.tobytes() in key for v in V)
    return L, orb, U, Q

def step(U, x, H):
    """Children of a case as [(x, H)], or None if x is contradictory."""
    x = x.copy()
    if not propagate(U, x): return None
    if len(H) > 1:                                          # propagation is forced, so H still fixes x
        free = np.nonzero(x < 0)[0]
        if len(free) == 0: return []
        best = None
        for o in free:
            O = np.unique(H[:, o])
            if O[0] == o:
                w = (U[:, o] > 0).sum() * len(O)
                if len(O) > 1 and (best is None or w > best[0]): best = w, o, O
        if best:
            _, o, O = best; y = x.copy(); y[o] = 1; z = x.copy(); z[O] = 0
            return [(y, H[H[:, o] == o]), (z, H)]
    o = lookahead(U, x)
    if o == -1: return None
    if o == -2: return []
    y = x.copy(); y[o] = 1; z = x.copy(); z[o] = 0
    return [(y, H[:1]), (z, H[:1])]
