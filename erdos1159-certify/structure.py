"""Evaluate the Lean definitions IsPlane and IsSymmetry (../LeanMathLab/Erdos1159/Plane.lean) on every instance
that certs_lean.jsonl certifies, and write structure.jsonl (rewritten whole each run; takes about a minute).
py -3.11 structure.py"""
import hashlib, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
import instances as I
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])
certs = [json.loads(l) for l in open(os.path.join(HERE, "certs_lean.jsonl"))]; out = []
for name in sorted({r["plane"] for r in certs}):
    L = I.S.load(name); want = {r["type"] for r in certs if r["plane"] == name}; stems = []; meta = {}
    for key, k, g in I.gens(name, L):
        if key not in want: continue
        body = I.text(L, g); stem = f"erdos1159-certify/work/S_{name}_{key[1:]}"
        open(os.path.join(ROOT, stem + ".inst"), "w", newline="\n").write(body); stems.append(stem)
        meta[stem] = dict(plane=name, type=key, inst_sha256=hashlib.sha256(body.encode()).hexdigest())
    r = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-certify/CheckPlane.lean"] + stems, cwd=ROOT, env=ENV, capture_output=True, text=True)
    seen = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if p and p[0] in meta and len(p) == 7: seen[p[0]] = dict(plane_order=int(p[2]), is_plane=p[4] == "true", is_symmetry=p[6] == "true")
    for s in stems:
        out.append({**meta[s], **seen.get(s, dict(error=(r.stdout + r.stderr)[-200:]))}); os.remove(os.path.join(ROOT, s + ".inst"))
    print(name, len(stems), "all true" if all(seen.get(s, {}).get("is_plane") and seen.get(s, {}).get("is_symmetry") for s in stems) else "PROBLEM", flush=True)
open(os.path.join(HERE, "structure.jsonl"), "w", newline="\n").writelines(json.dumps(r) + "\n" for r in out)
