"""Pilot: one order-2 type, one solver call, with "smallest picture first" symmetry-breaking clauses.
py -3.11 pilot.py PLANE TYPE DEPTH SECONDS [max|min]
If S is a valid set then so is its image under any symmetry h of the plane that commutes with g. Among all these images
pick the one whose 0/1 string (in a fixed order of the unknowns) is largest (or smallest). So it is safe to demand, for every
h, that the string is >= (or <=) its image under h. DEPTH = how many positions of that comparison are written out."""
import sys, os, json, time, subprocess, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); P = os.path.join(os.path.dirname(HERE), "erdos1159"); sys.path.insert(0, P); os.chdir(P)
import exact as E, classes as K, search as S, sweep as W

def setup(name, c):                                   # same construction as ../erdos1159/estimate_order2.py
    base = name.lstrip('d'); g = np.array(json.load(open('classes.json'))[base][c][1]); L = S.load(name); _, tag, orb, R, _ = W.types(name, L)[c]; assert tag == 'C2'
    if 'D' in base: H = [h for h in K.full_group(S.load(base)) if (h[g] == g[h]).all()]
    else:
        H = []; T = np.arange(256)
        for a in K.complement(base):
            lhs = a[g]
            for t in T[(lhs[0] ^ T) == g[a[0] ^ T]]:
                h = a.copy(); h[:256] ^= t
                if (h[g] == g[h]).all(): H.append(h)
    if name[0] == 'd':
        T0 = S.load(base); LI = {tuple(sorted(l)): i for i, l in enumerate(T0.tolist())}; H = [np.array([LI[tuple(sorted(h[l]))] for l in T0]) for h in H]
    m = R.shape[1]; first = np.array([np.nonzero(orb == o)[0][0] for o in range(m)])
    return np.unique(R, axis=0), np.unique(np.array([orb[h[first]] for h in H]), axis=0)

def lex(Q, order, depth, nv, big):
    """clauses for: string (in `order`) >=lex its image under each q (big) or <=lex (not big)."""
    C = []
    for q in Q:
        prev = None; n = 0
        for o in order:
            a, b = int(o) + 1, int(q[o]) + 1                 # compare x_a with x_b
            if a == b: continue
            lits = [] if prev is None else [-prev]
            C.append(lits + ([a, -b] if big else [-a, b]))
            n += 1
            if n == depth: break
            nv += 1
            C.append(lits + [-a, -b, nv]); C.append(lits + [a, b, nv]); prev = nv
    return nv, C

if __name__ == "__main__":
    name, c, depth, secs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); big = (sys.argv[5:] or ["max"])[0] == "max"
    t0 = time.time(); U, Q = setup(name, c); m = U.shape[1]; nv, C = E.cnf(U, 4)
    order = np.argsort(-U.sum(axis=0), kind="stable")       # unknowns on the most lines first
    n0 = len(C); nv, X = lex(Q, order, depth, nv, big) if depth else (nv, []); C = list(C) + X
    f = os.path.join(HERE, "work", f"{name}_{c}_{depth}_{'max' if big else 'min'}.cnf")
    open(f, "w").write(f"p cnf {nv} {len(C)}\n" + "".join(" ".join(map(str, k)) + " 0\n" for k in C))
    print(name, c, "unknowns", m, "symmetries", len(Q), "clauses", n0, "+", len(X), "setup", round(time.time() - t0), "s", flush=True)
    t = time.time()
    try: rc = subprocess.run([E.CAD, "-q", "-n", f], capture_output=True, timeout=secs).returncode
    except subprocess.TimeoutExpired: rc = "timeout"
    print("   depth", depth, "max" if big else "min", "result", {10: "SET EXISTS", 20: "NO SET"}.get(rc, rc), round(time.time() - t, 1), "s", flush=True)
