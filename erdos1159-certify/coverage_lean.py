"""Compare certs_lean.jsonl with ../erdos1159/results.jsonl. Exit 0 only if every recorded UNSAT has a VERIFIED row
for the instance (plane table + symmetry) that today's files give, structure.jsonl says the Lean definitions
IsPlane and IsSymmetry hold for that same instance, and no row is left over. Does not rerun Lean.
py -3.11 coverage_lean.py"""
import collections, hashlib, json, os, sys
import instances as I
H = os.path.dirname(os.path.abspath(__file__))
want = set()
for l in open(os.path.join(I.E, "results.jsonl")):
    if l.strip():
        r = json.loads(l)
        if r["verdict"] == "UNSAT": want.add((r["plane"], r["type"]))
have = {}
for l in open(os.path.join(H, "certs_lean.jsonl")):
    r = json.loads(l); have[r["plane"], r["type"]] = r
now = {}
for name in sorted({k[0] for k in want | set(have)}):
    L = I.S.load(name)
    for key, k, g in I.gens(name, L):
        if (name, key) in want or (name, key) in have: now[name, key] = hashlib.sha256(I.text(L, g).encode()).hexdigest()
struct = {}
for l in open(os.path.join(H, "structure.jsonl")):
    r = json.loads(l); k = (r["plane"], r["type"])
    struct[k] = {} if k in struct else r             # a repeated row counts as no row
def defs_ok(k):                                    # the Lean definitions IsPlane and IsSymmetry evaluated true on this same instance
    r = struct.get(k); return bool(r) and r.get("is_plane") is True and r.get("is_symmetry") is True and r.get("plane_order") == 16 and r["inst_sha256"] == now.get(k)
ok = {k for k, r in have.items() if defs_ok(k) and r.get("result") == "VERIFIED" and r.get("plane_order") == 16 and now.get(k) == r["inst_sha256"]
      and r["group"] == f"C{r.get('symmetry_order')}"}          # Lean's own count of the symmetry's order agrees with the label
changed = {k for k, r in have.items() if now.get(k) != r["inst_sha256"]}
missing = want - ok; left = set(have) - want
print("recorded UNSAT:", len(want), "| VERIFIED, instance matches today's files:", len(ok & want), "| missing:", len(missing), "| left over:", len(left),
      "| instance changed:", len(changed), "| not verified:", sum(r.get("result") != "VERIFIED" for r in have.values()),
      "| plane/symmetry definitions not true:", sum(not defs_ok(k) for k in have))
print("per plane:", dict(sorted(collections.Counter(k[0] for k in ok & want).items())))
if missing: print("missing:", sorted(missing)[:20])
sys.exit(1 if missing or left or changed else 0)
