"""Full-chain check of every "ruled out" verdict in ../erdos1159/results.jsonl, with the formula built inside Lean.

py -3.11 certify_lean.py PLANE...     appends one JSON line per symmetry type to certs_lean.jsonl (resumable)

For each type recorded UNSAT this writes the plane's line table and the symmetry to work/X.inst and runs Check1159.lean,
which checks the table is a projective plane and the map is a symmetry of it, builds the formula with Erdos1159.encode,
has CaDiCaL prove it, and checks the proof with Lean's verified checker. Python only supplies the table and the map.
A type is skipped only if an accepted row for the identical instance (sha256 of the .inst text) is on file.
"""
import hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
import instances as I
import exact as X
OUT = os.path.join(HERE, "certs_lean.jsonl"); WORK = os.path.join(HERE, "work"); BATCH = 4
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])

def rows(): return [json.loads(l) for l in open(OUT)] if os.path.exists(OUT) else []
def good(r): return r.get("result") == "VERIFIED"

def lean(stems):
    r = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-certify/Check1159.lean", X.CAD] + stems, cwd=ROOT, env=ENV, capture_output=True, text=True)
    res = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if p: res[p[0]] = p[1:]
    return [res.get(s) for s in stems], (r.stdout + r.stderr)[-300:]

def parse(tok):
    d = {"result": tok[-1]}
    for k, name in (("order", "plane_order"), ("symmetry-order", "symmetry_order"), ("lines-encoded", "lines_encoded"), ("clauses", "clauses"), ("proof-steps", "proof_steps"), ("solver-exit", "solver_exit")):
        if k in tok: d[name] = int(tok[tok.index(k) + 1])
    return d

if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True); want = set()
    for l in open(os.path.join(I.E, "results.jsonl")):
        if l.strip():
            r = json.loads(l)
            if r["verdict"] == "UNSAT": want.add((r["plane"], r["type"]))
    keep = [r for r in rows() if good(r)]
    if len(keep) < len(rows()):
        with open(OUT, "w") as f: f.writelines(json.dumps(r) + "\n" for r in keep)
    done = {(r["plane"], r["type"]): r["inst_sha256"] for r in keep}
    for name in sys.argv[1:]:
        L = I.S.load(name); batch = []
        def flush():
            if not batch: return
            t = time.time(); res, tail = lean([b[0] for b in batch])
            with open(OUT, "a") as f:
                for (stem, rec), tok in zip(batch, res):
                    rec.update(parse(tok) if tok else {"result": "NO-OUTPUT", "tail": tail}); f.write(json.dumps(rec) + "\n")
                    for ext in (".inst", ".cnf", ".lrat"):
                        if os.path.exists(os.path.join(ROOT, stem + ext)): os.remove(os.path.join(ROOT, stem + ext))
            print(time.strftime("%H:%M"), name, len(batch), "all VERIFIED" if all(b[1]["result"] == "VERIFIED" for b in batch) else "PROBLEM " + str([b[1]["result"] for b in batch]), f"{time.time()-t:.0f}s", flush=True); batch.clear()
        for key, k, g in I.gens(name, L):
            if (name, key) not in want: continue
            body = I.text(L, g); sha = hashlib.sha256(body.encode()).hexdigest()
            if done.get((name, key)) == sha: continue
            if (name, key) in done:
                old = rows()
                with open(OUT, "w") as f: f.writelines(json.dumps(r) + "\n" for r in old if (r["plane"], r["type"]) != (name, key))
            stem = f"erdos1159-certify/work/L_{name}_{key[1:]}"; open(os.path.join(ROOT, stem + ".inst"), "w", newline="\n").write(body)
            batch.append((stem, dict(plane=name, type=key, group=f"C{k}", inst_sha256=sha)))
            if len(batch) >= BATCH: flush()
        flush(); print(name, "done", flush=True)
