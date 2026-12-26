"""Feed CheckComplete.lean wrong certificates made from work/T1.cert. Every one must end in FAILED, for the reason
recorded in EXPECT.
py -3.11 controls.py        (needs work/T1.cert: `py -3.11 complete.py build T1`)"""
import concurrent.futures as F, os, subprocess, sys
import complete as C
ls = open(os.path.join(C.WORK, "T1.cert")).read().split("\n"); h = list(map(int, ls[0].split())); n, n1, n2, n3, n4, nG, nR, nP, nS, nW = h
o1 = 2 + n; oG = o1 + n1 + n2 + n3 + n4; oR = oG + nG; oP = oR + nR; oS = oP + nP; oW = oS + nS
def swap(row, i=0, j=1):
    v = row.split(); v[i], v[j] = v[j], v[i]; return " ".join(v)
def edit(i, f):
    x = list(ls); x[i] = f(x[i]); return x
def hdr(x, **kw):
    v = dict(zip("n n1 n2 n3 n4 nG nR nP nS nW".split(), h)); v.update(kw); x[0] = " ".join(str(a) for a in v.values()); return x
first3 = next(i for i in range(oW, oW + nW) if ls[i] != "0"); hint = next(i for i in range(oS, oS + nS) if ls[i].strip())
def other_type(row):
    v = row.split(); v[1] = str((int(v[1]) + 1) % nR); return " ".join(v)
def other_sym(row):
    v = row.split(); v[1] = str((int(v[1]) + 1) % nG); return " ".join(v)
idn = " ".join(map(str, range(n)))
def no_helper(x):                                  # the one helper for base point 3 that moves anything removed, header in step: half the products
    i = next(i for i in range(o1 + n1 + n2, o1 + n1 + n2 + n3) if x[i].split() != idn.split()); assert n3 == 2
    x = list(x); del x[i]; return hdr(x, n3=n3 - 1, nW=n1 * n2 * (n3 - 1) * n4)
CASES = {
    "line table changed": edit(2, lambda r: swap(r, 0, 1) if False else " ".join(r.split()[:-1] + [ls[3].split()[0]])),
    "helper is not a symmetry": edit(o1, swap),
    "shortcut symmetry is not a symmetry": edit(oG, swap),
    "a helper left out (group too small)": no_helper(ls),
    "listed type replaced by another": edit(oR, lambda r: ls[oR + 1]),
    "product of order 3+ marked as order 1 or 2": edit(first3, lambda r: "0"),
    "product cites the wrong type": edit(first3, other_type),
    "product cites the wrong power": edit(first3, lambda r: " ".join([str(int(r.split()[0]) + 1)] + r.split()[1:])),
    "shortcut uses the wrong symmetry": edit(hint, other_sym),
    "script cut short": hdr(list(ls[:oW - 1]) + ls[oW:], nS=nS - 1),
    "deductions cut to nothing": hdr(list(ls[:oP]) + ls[oS:], nP=0),
    "fake success line": None,
}
EXPECT = {                                         # the reason each one must fail for; any other reason counts as not rejected
    "line table changed": "NOT-A-PLANE",
    "helper is not a symmetry": "NOT-A-SYMMETRY",
    "shortcut symmetry is not a symmetry": "NOT-A-SYMMETRY",
    "a helper left out (group too small)": "a full choice of images was not refuted",
    "listed type replaced by another": "not the stated conjugate",
    "product of order 3+ marked as order 1 or 2": "marked as order 1 or 2 is not",
    "product cites the wrong type": "not the stated conjugate",
    "product cites the wrong power": "not the stated conjugate",
    "shortcut uses the wrong symmetry": "a shortcut does not fit",
    "script cut short": "script ended early",
    "deductions cut to nothing": "a full choice of images was not refuted",
    "fake success line": "bad number",
}
assert set(EXPECT) == set(CASES)
def go(kv):
    k, x = kv; stem = "erdos1159-complete/work/ctl_" + "".join(c if c.isalnum() else "_" for c in k); f = os.path.join(C.ROOT, stem + ".cert")
    if x is None:                                  # a file that only says COMPLETE
        open(f, "w", newline="\n").write(f"{stem} COMPLETE order 16 points 273 group-order 73728 types {nR}\n")
    else: open(f, "w", newline="\n").write("\n".join(x))
    p = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-complete/CheckComplete.lean", stem], cwd=C.ROOT, env=C.ENV, capture_output=True, text=True, creationflags=C.PRIO)
    os.remove(f); last = [l for l in p.stdout.split("\n") if l.strip()][-1:] or [""]
    return k, p.returncode != 0 and " FAILED " in last[0] and EXPECT[k] in last[0].split(" FAILED ", 1)[1] and "COMPLETE" not in p.stdout, last[0][len(stem) + 1:][:110]
if __name__ == "__main__":
    with F.ThreadPoolExecutor(3) as ex: res = list(ex.map(go, CASES.items()))
    for k, ok, msg in res: print("rejected" if ok else "NOT REJECTED", "|", k, "|", msg)
    print(sum(ok for _, ok, _ in res), "of", len(res), "wrong certificates rejected for the expected reason"); sys.exit(0 if all(ok for _, ok, _ in res) else 1)
