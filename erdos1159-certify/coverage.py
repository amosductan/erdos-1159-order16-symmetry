"""Compare certs.jsonl with ../erdos1159/results.jsonl. Exit 0 only if every recorded UNSAT has a Lean-accepted proof
FOR THE FORMULA THE SWEEP'S CODE BUILDS NOW (each formula is rebuilt and its sha256 compared), and no row is left over.
py -3.11 coverage.py"""
import collections, hashlib, json, os, sys
H = os.path.dirname(os.path.abspath(__file__)); E = os.path.join(os.path.dirname(H), "erdos1159"); sys.path.insert(0, E)
import search as S, sweep as W, exact as X

def formula(R):
    nv, C = X.cnf(R, 4); return nv, len(C), f"p cnf {nv} {len(C)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in C)

if __name__ == "__main__":
    want = {}
    for l in open(os.path.join(E, "results.jsonl")):
        if l.strip():
            r = json.loads(l)
            if r["verdict"] == "UNSAT": want[r["plane"], r["type"]] = r
    have = {}
    for l in open(os.path.join(H, "certs.jsonl")):
        r = json.loads(l); have[r["plane"], r["type"]] = r
    now = {}
    for name in sorted({k[0] for k in want} | {k[0] for k in have}):
        for key, tag, orb, R, ex in W.types(name, S.load(name)):
            if (name, key) in want or (name, key) in have: now[name, key] = hashlib.sha256(formula(R)[2].encode()).hexdigest()
    ok = {k for k, r in have.items() if r["lean"] is True and r["solver_exit"] == 20 and now.get(k) == r["cnf_sha256"]}
    changed = {k for k, r in have.items() if now.get(k) != r["cnf_sha256"]}
    missing = set(want) - ok; stale = set(have) - set(want)
    per = collections.Counter(k[0] for k in ok & set(want))
    print("recorded UNSAT:", len(want), "| Lean-accepted, formula matches today's code:", len(ok & set(want)), "| missing:", len(missing),
          "| left over:", len(stale), "| formula changed since certified:", len(changed), "| not accepted:", sum(r["lean"] is not True for r in have.values()))
    print("per plane:", dict(sorted(per.items())))
    if missing: print("missing:", sorted(missing)[:20])
    sys.exit(1 if missing or stale or changed else 0)
