"""Settle order-3 types completely by cases (see split.py).

python order3.py run PLANE#C...    one type after another; appends one JSON line per finished type to order3.jsonl
python order3.py list              all order-3 types of the undecided planes
python order3.py cover             test: every known solution on solved planes must survive the splitting

A type is UNSAT only if every case was contradictory or came back UNSAT. A case slower than SLOW seconds is split again,
so none is ever dropped. Solver-refuted cases go to cases/PLANE_C.txt.gz, one per line: 1 in, 0 out, . undecided.
"""
import gzip, json, os, subprocess, sys, tempfile, time
import numpy as np
import exact as E, search as S, split as X
OUT = os.path.join(S.HERE, "order3.jsonl"); OPEN = "T1 T3 dT3 T4 dT4 T5 dT5 T6 dT6 D1 dD1 D3 D2 dD2".split()
LEAF, SLOW = 78, 12

def types(names):
    cl = json.load(open(os.path.join(S.HERE, "classes.json")))
    return [(n, c) for n in names for c, (k, _) in enumerate(cl[n.lstrip("d")]) if k == 3]

class Solver:
    def __init__(self, U):
        self.nv, C = E.cnf(U, 4); self.n = len(C); self.body = "".join(" ".join(map(str, c)) + " 0\n" for c in C); self.dir = tempfile.mkdtemp()
    def __call__(self, x, limit):
        u = [(o + 1) if x[o] == 1 else -(o + 1) for o in range(len(x)) if x[o] >= 0]; f = os.path.join(self.dir, "a.cnf")
        with open(f, "w") as h: h.write(f"p cnf {self.nv} {self.n + len(u)}\n" + self.body + "".join(f"{v} 0\n" for v in u))
        try: r = subprocess.run([E.CAD, "-q", f], capture_output=True, text=True, timeout=limit, creationflags=0x4000)
        except subprocess.TimeoutExpired: return "?", None
        if r.returncode == 20: return "UNSAT", None
        if r.returncode != 10: raise RuntimeError(f"cadical exit {r.returncode}: {r.stderr[:200]}")
        t = {int(t) for l in r.stdout.splitlines() if l.startswith("v") for t in l.split()[1:]}
        return "SAT", np.array([int(o + 1 in t) for o in range(len(x))])

def text(x): return "".join(".01"[v + 1] for v in x)

def settle(name, c, slow=SLOW):
    t0 = last = time.time(); L, orb, U, Q = X.setup(name, c); solve = Solver(U); stack = [(np.full(U.shape[1], -1), Q)]; stat = dict(refuted=0, contradictory=0, resplit=0); leaves = []
    def hit(x):
        Z = [p for p in range(len(L)) if x[orb[p]] == 1]; ok, h = S.verify(L, Z, 4); assert ok
        return dict(verdict="SAT", set=Z, lines=h)
    res = None
    while stack and res is None:
        x, H = stack.pop(); x = x.copy()
        if not X.propagate(U, x): stat["contradictory"] += 1; continue
        if (x < 0).sum() == 0: res = hit(x); break
        if len(H) == 1 and (x < 0).sum() <= LEAF:
            v, y = solve(x, slow)
            if v == "SAT": res = hit(y); break
            if v == "UNSAT": stat["refuted"] += 1; leaves.append(text(x)); continue
            stat["resplit"] += 1
        ch = X.step(U, x, H)
        if ch is None: stat["contradictory"] += 1; continue
        assert len(ch) in (0, 2)
        if not ch:                                             # look-ahead filled everything in on its own copy: let the solver decide
            v, y = solve(x, 600)
            if v == "?": raise RuntimeError("full case timed out")
            if v == "SAT": res = hit(y); break
            stat["refuted"] += 1; leaves.append(text(x)); continue
        stack += ch[::-1]
        if time.time() - last > 60: last = time.time(); print(time.strftime("%H:%M"), f"{name}#{c}", stat, "open branches", len(stack), flush=True)
    res = res or dict(verdict="UNSAT")
    r = dict(plane=name, type=f"#{c}", unknowns=int(U.shape[1]), leftover_symmetry=len(Q), **stat, seconds=round(time.time() - t0), **res)
    if res["verdict"] == "UNSAT":
        with gzip.open(os.path.join(S.HERE, "cases", f"{name}_{c}.txt.gz"), "wt") as f: f.write("\n".join(leaves) + "\n")
    return r

def follow(U, Q, sol, rng):
    """Walk a known solution down the tree, moving it by leftover symmetry as the split says. Returns the number of steps."""
    x = np.full(U.shape[1], -1); H = Q; n = 0; sol = sol[np.argsort(Q[rng.integers(len(Q))])]
    while True:
        x = x.copy(); assert X.propagate(U, x)
        assert all(x[o] < 0 or x[o] == sol[o] for o in range(len(x))), "forced value contradicts a real solution"
        if (x < 0).sum() == 0 or (len(H) == 1 and (x < 0).sum() <= 20): return n
        ch = X.step(U, x, H); assert ch is not None, "a real solution was called contradictory"
        if not ch: return n
        ok = None
        for y, K in ch:
            for h in H:                                        # does some image of the solution fit this child?
                s = np.empty_like(sol); s[h] = sol
                if all(y[o] < 0 or y[o] == s[o] for o in range(len(y))): ok = y, K, s; break
            if ok: break
        assert ok, "a real solution fell between the cases"
        x, H, sol = ok; n += 1

if __name__ == "__main__":
    if sys.argv[1] == "list": print(" ".join(f"{n}#{c}" for n, c in types(OPEN)))
    elif sys.argv[1] == "cover":
        rng = np.random.default_rng(0); tot = 0
        for r in map(json.loads, open(os.path.join(S.HERE, "hunt.jsonl"))):
            if r["group"] == "C3" and "set" in r and r["type"][0] == "#":
                L, orb, U, Q = X.setup(r["plane"], int(r["type"][1:])); sol = np.zeros(U.shape[1], np.int64); sol[orb[r["set"]]] = 1
                d = [follow(U, Q, sol, rng) for _ in range(5)]; tot += 1; print(r["plane"], r["type"], "symmetry", len(Q), "steps", d, flush=True)
        print("all", tot, "known solutions covered")
    else:
        if os.name == "nt":
            import ctypes; k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
        done = {(r["plane"], r["type"]) for r in map(json.loads, open(OUT))} if os.path.exists(OUT) else set()
        for a in sys.argv[2:]:
            n, c = a.split("#")
            if (n, "#" + c) in done: continue
            r = settle(n, int(c))
            with open(OUT, "a") as f: f.write(json.dumps(r) + "\n")
            print("FINISHED", {k: v for k, v in r.items() if k != "set"}, flush=True)
