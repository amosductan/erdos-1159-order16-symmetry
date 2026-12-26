"""Re-prove every "ruled out" verdict in ../erdos1159/results.jsonl with a proof that Lean's verified checker accepts.

py -3.11 certify.py PLANE...        appends one JSON line per symmetry type to certs.jsonl (resumable).
A type is skipped only if certs.jsonl already holds an accepted proof for the identical formula (sha256). Failed rows are
dropped at start and retried when their plane is named.

For each type recorded UNSAT: rebuild the formula with the same code the sweep used, have CaDiCaL write an LRAT proof,
and run CheckLrat.lean on the pair. "lean": true means Std.Tactic.BVDecide.LRAT.check returned true; its theorem
check_sound says the formula then has no solution. NOT covered by Lean: that the formula says what we mean about the
plane (planes.py, classes.py and exact.cnf are Python). Proof files are deleted after the check; the formula's sha256 is kept.
"""
import hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); E = os.path.join(os.path.dirname(HERE), "erdos1159"); sys.path.insert(0, E)
import search as S, sweep as W, exact as X
OUT = os.path.join(HERE, "certs.jsonl"); WORK = os.path.join(HERE, "work"); LIMIT = 600; BATCH = 8
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])

def lean(stems):
    rel = [os.path.relpath(s, os.path.dirname(HERE)).replace("\\", "/") for s in stems]      # no spaces, so the output parses
    r = subprocess.run(["lake", "env", "lean", "--run", os.path.join(HERE, "CheckLrat.lean")] + rel, cwd=os.path.dirname(HERE), env=ENV, capture_output=True, text=True)
    res = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if p and p[-1] in ("UNSAT-VERIFIED", "REJECTED"): res[p[0]] = p[-1] == "UNSAT-VERIFIED"
    return [res.get(s) for s in rel], (r.stdout + r.stderr)[-300:]

if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    want = {}
    for l in open(os.path.join(E, "results.jsonl")):
        if l.strip():
            r = json.loads(l)
            if r["verdict"] == "UNSAT": want[r["plane"], r["type"]] = r
    rows = [json.loads(l) for l in open(OUT)] if os.path.exists(OUT) else []
    good = [r for r in rows if r["lean"] is True and r["solver_exit"] == 20]
    if len(good) < len(rows):                        # drop failed rows so they are tried again
        with open(OUT, "w") as f: f.writelines(json.dumps(r) + "\n" for r in good)
    done = {(r["plane"], r["type"]): r["cnf_sha256"] for r in good}
    for name in sys.argv[1:]:
        L = S.load(name); batch = []; seen = set()
        def flush():
            if not batch: return
            oks, err = lean([b[0] for b in batch])
            with open(OUT, "a") as f:
                for (stem, rec), ok in zip(batch, oks):
                    rec["lean"] = ok
                    if ok is None: rec["lean_error"] = err
                    f.write(json.dumps(rec) + "\n")
                    for ext in (".cnf", ".lrat"): os.remove(stem + ext)
            print(time.strftime("%H:%M"), name, len(batch), "checked, all ok" if all(o is True for o in oks) else f"PROBLEM {oks}", flush=True); batch.clear()
        for key, tag, orb, R, ex in W.types(name, L):
            seen.add(key)
            if (name, key) not in want: continue
            nv, C = X.cnf(R, 4); stem = os.path.join(WORK, f"{name}_{key.strip('#')}")
            body = f"p cnf {nv} {len(C)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in C); sha = hashlib.sha256(body.encode()).hexdigest()
            if done.get((name, key)) == sha: continue                # already certified, and for this exact formula
            if (name, key) in done:                                  # same id, different formula: the old row is void
                rows2 = [json.loads(l) for l in open(OUT)]
                with open(OUT, "w") as f: f.writelines(json.dumps(r) + "\n" for r in rows2 if (r["plane"], r["type"]) != (name, key))
                print("formula changed, re-certifying", name, key, flush=True)
            open(stem + ".cnf", "w", newline="\n").write(body)
            rec = dict(plane=name, type=key, group=tag, orbits=int(orb.max() + 1), exact_list=ex, vars=nv, clauses=len(C), cnf_sha256=sha)
            t = time.time()
            try: code = subprocess.run([X.CAD, "-q", "--lrat", "--no-binary", stem + ".cnf", stem + ".lrat"], capture_output=True, timeout=LIMIT, creationflags=0x4000).returncode
            except subprocess.TimeoutExpired: code = None
            rec.update(solver_exit=code, solve_seconds=round(time.time() - t, 1), proof_bytes=os.path.getsize(stem + ".lrat") if os.path.exists(stem + ".lrat") else 0)
            if code != 20:
                rec["lean"] = None; open(OUT, "a").write(json.dumps(rec) + "\n")
                for ext in (".cnf", ".lrat"):
                    if os.path.exists(stem + ext): os.remove(stem + ext)
                print("NOT UNSAT THIS TIME", name, key, code, flush=True); continue
            batch.append((stem, rec))
            if len(batch) >= BATCH: flush()
        flush()
        missing = [k for (p, k) in want if p == name and k not in seen]
        print(name, "done; recorded-UNSAT types not regenerated (type id not found):", len(missing), missing[:5], flush=True)
