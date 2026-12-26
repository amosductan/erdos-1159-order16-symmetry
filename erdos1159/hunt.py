"""Anneal every symmetry type with 70+ orbits of the given planes, or only some orders (ONLY="C3 C6", 35+ orbits). Finds sets; proves nothing.

python hunt.py SECONDS_PER_TYPE SEED PLANE...      appends hits and lowest penalties to hunt.jsonl
Penalty = number of lines met 0 or 5 times, plus more for worse misses. 0 is a hit, recounted on the raw line table.
"""
import json, os, sys, time
import numpy as np
import search as S, sweep as W
OUT = os.path.join(S.HERE, "hunt.jsonl")

if __name__ == "__main__":
    only = os.environ.get("ONLY", "").split(); secs, seed = float(sys.argv[1]), int(sys.argv[2]); S.CAP = 4
    if os.name == "nt":
        import ctypes; k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)
    for name in sys.argv[3:]:
        L = S.load(name); n = len(L); inc = np.zeros((n, n), np.int64); rng = np.random.default_rng(seed); log = []
        for i, l in enumerate(L): inc[i, l] = 1
        for key, tag, orb, _, ex in W.types(name, L):
            if orb.max() + 1 < 35 or (tag not in only if only else orb.max() + 1 < 70): continue
            R, w, ptr, idx, keep = S.reduce(L, inc, orb); m = len(keep); R = R[:, keep]
            cols = [np.nonzero(R[:, o])[0] for o in range(m)]
            ptr = np.array([0] + list(np.cumsum([len(c) for c in cols]))); idx = np.concatenate(cols)
            t = time.time(); best = 1 << 40; tries = 0; steps = 60_000 * m
            while time.time() - t < secs and best:
                T1 = rng.choice([0.25, 0.4, 0.6]); c, x = S.anneal(R, w, ptr, idx, 4, steps, 5.0, T1, rng.uniform(.09, .14), int(rng.integers(1 << 30))); tries += 1; best = min(best, int(c))
            r = dict(plane=name, group=tag, orbits=int(orb.max() + 1), type=key, exact=ex, seed=seed, tries=tries, seconds=round(time.time() - t, 1), lowest_penalty=best)
            if best == 0:
                Z = [p for p in range(n) if orb[p] in {keep[o] for o in range(m) if x[o]}]; ok, h = S.verify(L, Z, 4); assert ok
                r.update(set=Z, lines=h); print("HIT", name, tag, r["orbits"], key, "size", len(Z), h, f"{r['seconds']}s", Z, flush=True)
            with open(OUT, "a") as f: f.write(json.dumps(r) + "\n")
            log.append(f"{tag}/{r['orbits']}:{best}")
        print(name, " ".join(log), flush=True)
