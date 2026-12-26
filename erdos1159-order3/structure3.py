"""Evaluate the Lean definitions IsPlane and IsSymmetry (../LeanMathLab/Erdos1159/Plane.lean) on every instance in
certs3.jsonl, using ../erdos1159-certify/CheckPlane.lean. Writes structure3.jsonl; about 20 seconds.  py -3.11 structure3.py"""
import collections, concurrent.futures as F, json, os, subprocess, sys
import certify3 as C, trees as T
R = [r for r in C.rows() if r["result"] == "VERIFIED"]; by = collections.defaultdict(list)
for r in R: by[r["plane"]].append(r)
def go(n):
    L = T.S.load(n); J = lambda v: " ".join(str(int(a)) for a in v); st = {}
    for r in by[n]:
        g = T.gmap(n, int(r["type"][1:])); s = f"erdos1159-order3/work/S_{n}_{r['type'][1:]}"; assert C.instance(n, int(r["type"][1:])) == r["inst_sha256"]
        open(os.path.join(C.ROOT, s + ".inst"), "w", newline="\n").write("\n".join([f"4 {len(L)}"] + [J(l) for l in L] + [J(g), "0"]) + "\n"); st[s] = r
    p = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-certify/CheckPlane.lean"] + list(st), cwd=C.ROOT, env=C.ENV, capture_output=True, text=True, creationflags=0x4000).stdout.split("\n")
    for s in st: os.remove(os.path.join(C.ROOT, s + ".inst"))
    return [dict(plane=n, type=r["type"], inst_sha256=r["inst_sha256"], ok=f"{s} order 16 plane true symmetry true" in p) for s, r in st.items()]
if __name__ == "__main__":
    with F.ThreadPoolExecutor(4) as ex: out = [x for v in ex.map(go, by) for x in v]
    open(os.path.join(T.HERE, "structure3.jsonl"), "w", newline="\n").writelines(json.dumps(x) + "\n" for x in out)
    print(len(out), "instances;", sum(x["ok"] for x in out), "are a plane of order 16 with a symmetry of it"); sys.exit(0 if len(out) == 40 and all(x["ok"] for x in out) else 1)
