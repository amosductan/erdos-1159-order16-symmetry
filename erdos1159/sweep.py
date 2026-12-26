"""Resumable run over the cyclic symmetry types of the undecided planes.

python sweep.py LIMIT_SECONDS WORKERS MAX_ORBITS PLANE...   appends one JSON line per verdict to results.jsonl
Rerunning skips types already settled, and timeouts already tried with at least this limit. Order 3 goes first
among the long cases, and a plane is dropped once it has a hit.
Types come from classes.json (exact list, "exact": true); for pgQ planes they are sampled ("exact": false).
An UNSAT covers one type only. Every type left out by MAX_ORBITS (or by ONLY=C3 in the environment) is printed at the start.
"""
import collections, concurrent.futures as F, json, os, sys, threading, time
import numpy as np
import exact as E, search as S
OUT = os.path.join(S.HERE, "results.jsonl")

def types(name, L):
    """(type id, group tag, orbit labels, reduced matrix, exact?)"""
    if name.startswith("pg"): return [(E.key(R, o), t, o, R, False) for t, o, R in E.groups(L, "cyc")]
    out = []; LI = None
    T = S.load(name[1:]) if name[0] == "d" else None
    if T is not None: LI = {tuple(sorted(l)): i for i, l in enumerate(T.tolist())}
    for c, (k, g) in enumerate(json.load(open(os.path.join(S.HERE, "classes.json")))[name.lstrip("d")]):
        g = np.array(g)
        if T is not None: g = np.array([LI[tuple(sorted(g[l]))] for l in T])     # action on lines = dual points
        o = S.orbits([g], len(L)); out.append((f"#{c}", f"C{k}", o, E.reduced(L, o), True))
    return out

def read():
    if not os.path.exists(OUT): return []
    raw = open(OUT).read(); lines = raw.split("\n")
    if lines[-1]:                                    # a killed run can leave half a line: cut it off
        print("dropping a half-written last line"); lines[-1] = ""; open(OUT, "w").write("\n".join(lines))
    return [json.loads(l) for l in lines if l]

if __name__ == "__main__":
    limit, workers, maxorb = (int(a) for a in sys.argv[1:4]); only = os.environ.get("ONLY"); lock = threading.Lock(); done = {}; hit = set()
    for r in read():
        k = r["plane"], r["type"]
        if k not in done or r["verdict"] != "?" and done[k]["verdict"] == "?" or r["limit"] > done[k]["limit"]: done[k] = r
        if r["verdict"] == "SAT": hit.add(r["plane"])
    jobs, left = [], collections.Counter()
    for name in sys.argv[4:]:
        L = S.load(name)
        for k, tag, orb, R, ex in types(name, L):
            m = int(orb.max() + 1); old = done.get((name, k))
            if m > maxorb or (only and tag != only): left[name, tag, m] += 1; continue
            if old and (old["verdict"] != "?" or old["limit"] >= limit): continue
            jobs.append((0 if m < 70 else 1 if tag == "C3" else 2, name, L, k, tag, orb, R, ex))
    jobs.sort(key=lambda j: j[0]); print("left out:", dict(left)); print("jobs", len(jobs), "of which long", sum(j[0] > 0 for j in jobs), flush=True)
    def run(j):
        _, name, L, k, tag, orb, R, ex = j
        if name in hit: return
        t = time.time(); v, x = E.solve(R, 4, limit)
        r = dict(plane=name, group=tag, orbits=R.shape[1], fixed=int((np.bincount(orb) == 1).sum()), type=k, exact=ex, verdict=v, limit=limit, seconds=round(time.time() - t, 1))
        if x is not None:
            Z = [p for p in range(len(L)) if orb[p] in set(x)]; ok, h = S.verify(L, Z, 4); assert ok
            r.update(set=Z, lines=h); hit.add(name)
        with lock:
            with open(OUT, "a") as f: f.write(json.dumps(r) + "\n")
            print(time.strftime("%H:%M"), {a: b for a, b in r.items() if a != "type"}, flush=True)
    with F.ThreadPoolExecutor(workers) as ex:
        for f in F.as_completed([ex.submit(run, j) for j in jobs]):
            if f.exception(): print("Error", repr(f.exception()), flush=True)    # shown at once, never stored as a verdict
    print("DONE", limit, only or "", flush=True)
