"""Build and check the certificate that the list of symmetry types of a plane is complete.

py -3.11 complete.py build PLANE...     write work/PLANE.cert (not trusted by Lean)
py -3.11 complete.py run WORKERS [PLANE...]   build if missing, run CheckComplete.lean, record in complete.jsonl
py -3.11 complete.py coverage           every plane has a COMPLETE row for today's table, and every type the row
                                        relies on has a VERIFIED row in the two certificate folders. Doesn't rerun Lean.

The certificate: four base points; for each, helper symmetries that undo every image it can have; a script of
shortcuts for showing no other image is possible; and for every symmetry of order 3 or more, a power of it, a listed
type and a conjugating symmetry. Lean checks all of it (../LeanMathLab/Erdos1159/Complete.lean).
"""
import concurrent.futures as F, hashlib, json, os, subprocess, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "erdos1159")); sys.path.insert(0, os.path.join(ROOT, "erdos1159-certify"))
import planes as P, search as S, classes as C, instances as I
WORK = os.path.join(HERE, "work"); OUT = os.path.join(HERE, "complete.jsonl")
PLANES = ["T1", "T3", "dT3", "T4", "dT4", "T5", "dT5", "T6", "dT6", "D1", "dD1", "D2", "dD2", "D3"]
NEED = (3, 4, 5, 7)            # every symmetry of order 3 or more has a power of one of these orders
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"])
PRIO = 0 if os.environ.get("E1159_NORMAL_PRIORITY") else 0x4000      # Lean runs below normal priority unless this is set

def group(name):
    """Every symmetry Python knows of, as rows of point images, for the plane `name` (duals act on the lines of the original)."""
    b = name.lstrip("d")
    if "D" in b: G = np.array(C.full_group(S.load(b)), dtype=np.int16)
    else:
        pts = C.complement(b); T = np.concatenate([np.arange(256)[None, :] ^ np.arange(256)[:, None], np.tile(np.arange(256, 273), (256, 1))], axis=1)
        G = T[:, pts].reshape(-1, 273).astype(np.int16)
    if name[0] == "d":
        Lb = S.load(b); Jb, _ = P.tables(Lb); G = Jb[G[:, Lb[:, 0]], G[:, Lb[:, 1]]].astype(np.int16)
    return np.ascontiguousarray(G)

def types(name, L):
    """The listed types this certificate may rely on: (id, order, map)."""
    return [(key, k, np.array(g)) for key, k, g in I.gens(name, L) if k in NEED]

def base_and_prog(L, J, M, seed=1):
    """Four points that generate the plane, and the deductions that carry a map from them to every point."""
    n = len(L); order = np.zeros(n, np.int64); src = np.zeros((n, 4), np.int64); rng = np.random.RandomState(seed)
    while True:
        q = rng.choice(n, 4, replace=False)
        if len({J[q[0], q[1]], J[q[0], q[2]], J[q[0], q[3]], J[q[1], q[2]], J[q[1], q[3]], J[q[2], q[3]]}) < 6: continue
        if S.close(J, M, q, order, src) == n: break
    prog = []; pos = {int(order[i]): i for i in range(n)}; on = [[] for _ in range(n)]          # on[l] = points of line l in order of appearance
    for i in range(4):
        for l in range(n):
            if order[i] in L[l]: on[l].append(int(order[i]))
    for k in range(4, n):
        x, a, b, c, d = (int(order[k]),) + tuple(int(order[s]) for s in src[k]); i, j = int(J[a, b]), int(J[c, d])
        prog.append(f"D {x} {a} {b} {c} {d} {i} {j}"); extra = 0
        for l in np.nonzero((L == x).any(axis=1))[0]:
            l = int(l)
            if l not in (i, j) and len(on[l]) >= 2 and extra < 2: prog.append(f"K {on[l][0]} {on[l][1]} {x} {l}"); extra += 1
            on[l].append(x)
    for l in range(n):
        for p in L[l][2:]: prog.append(f"K {int(L[l][0])} {int(L[l][1])} {int(p)} {l}")
    return [int(v) for v in order[:4]], prog

def build(name):
    t0 = time.time(); L = S.load(name); n = len(L); J, M = P.tables(L); G = group(name); N = len(G)
    LI = {tuple(sorted(l)) for l in L.tolist()}
    for g in G[:: max(1, N // 50)]: assert all(tuple(sorted(int(g[p]) for p in l)) in LI for l in L.tolist())
    base, prog = base_and_prog(L, J, M); onl = [set(l) for l in L.tolist()]
    gid = {}; gens = []
    def sym(g):
        k = g.tobytes()
        if k not in gid: gid[k] = len(gens); gens.append(g)
        return gid[k]
    script = []; leaves = [0]
    def branch(x, known, p, rest, H, ok):
        """x: point -> image. H: the symmetries fixing every image in x. Mirrors `branch` in CheckComplete.lean."""
        slot = len(script); script.append(None); hints = []; used = {x[a]: a for a in known}
        pairs = [(a, b) for i, a in enumerate(known) for b in known[i + 1:] if p not in onl[J[a, b]]]
        bad = set(used)
        for a, b in pairs: bad |= onl[J[x[a], x[b]]]
        col = H[:, :].min(axis=0) if len(H) > 1 else None
        for v in range(n):
            if v in ok or v in bad: continue
            r = int(col[v]) if col is not None else v
            if r < v:
                g = H[int(np.argmax(H[:, v] == r))]; hints += [v, sym(g), r]; continue
            if not rest: leaves[0] += 1; continue
            x2 = dict(x); x2[p] = v
            branch(x2, known + [p], rest[0], rest[1:], H[H[:, v] == v] if len(H) > 1 else H, set())
        script[slot] = " ".join(map(str, hints))
    U = []; H = G
    for k in range(4):
        b = base[k]; orbit = sorted(set(int(v) for v in H[:, b])); us = []
        for v in orbit:
            h = H[int(np.argmax(H[:, b] == v))]; u = np.empty(n, np.int16); u[h] = np.arange(n); us.append(u)      # u undoes h: v -> b
        U.append(np.array(us)); x = {a: a for a in base[:k]}
        branch(x, base[:k], b, base[k + 1:], H, set(orbit)); H = H[H[:, b] == b]
    assert len(H) == 1 and np.prod([len(u) for u in U]) == N, (len(H), [len(u) for u in U], N)
    # every product of helpers: order 1 or 2, or a power that is a conjugate of the inverse of a listed type
    R = types(name, L); Ginv = np.argsort(G, axis=1).astype(np.int16); conj = {}
    for ri, (key, k, r) in enumerate(R):
        rinv = np.argsort(r); Y = np.empty(G.shape, G.dtype); np.put_along_axis(Y, G.astype(np.int64), G[:, rinv], axis=1)     # Y = g rinv g^-1
        _, first = np.unique(Y.view(np.dtype((np.void, Y.dtype.itemsize * n))).ravel(), return_index=True)
        for gi in first: conj.setdefault(Y[gi].tobytes(), (ri, int(gi)))
        del Y
    idx = [{int(np.argmax(u == base[k])): i for i, u in enumerate(U[k])} for k in range(4)]            # image undone -> helper number
    def sift(c):
        """Helper numbers (i1..i4) with u4 u3 u2 u1 = c."""
        h = np.argsort(c); out = []
        for k in range(4):
            i = idx[k][int(h[base[k]])]; out.append(i); h = U[k][i][h]
        assert (h == np.arange(n)).all(); return out
    sifted = {}; prods = []; ident = np.arange(n)
    for i1 in range(len(U[0])):
        for i2 in range(len(U[1])):
            A = U[1][i2][U[0][i1]]; W = U[3][:, U[2][:, A]].transpose(1, 0, 2).reshape(-1, n)        # row (i3, i4) = u4 u3 u2 u1
            two = (np.take_along_axis(W, W.astype(np.int64), axis=1) == ident).all(axis=1)
            for w, t in zip(W, two):
                if t: prods.append("0"); continue
                pw = [ident, w]
                while not (pw[-1] == ident).all(): pw.append(w[pw[-1]])
                o = len(pw) - 1; m = o // 4 if o % 4 == 0 else o // next(q for q in (3, 5, 7) if o % q == 0); ok = o // m
                for j in range(1, ok):
                    hit = conj.get(pw[m * j % o].tobytes()) if np.gcd(j, ok) == 1 else None
                    if hit: break
                else: raise SystemExit(f"{name}: a symmetry of order {o} has no power conjugate to a listed type: the list is NOT complete")
                ri, gi = hit
                if gi not in sifted: sifted[gi] = " ".join(map(str, sift(G[gi])))
                prods.append(f"{m * j} {ri} {sifted[gi]}")
    assert len(prods) == N
    rows = [f"{n} {len(U[0])} {len(U[1])} {len(U[2])} {len(U[3])} {len(gens)} {len(R)} {len(prog)} {len(script)} {N}", " ".join(map(str, base))]
    rows += [" ".join(map(str, l)) for l in L.tolist()]
    for us in U: rows += [" ".join(map(str, u.tolist())) for u in us]
    rows += [" ".join(map(str, g.tolist())) for g in gens] + [" ".join(map(str, r.tolist())) for _, _, r in R] + prog + script + prods
    os.makedirs(WORK, exist_ok=True); open(os.path.join(WORK, name + ".cert"), "w", newline="\n").write("\n".join(rows) + "\n")
    info = dict(plane=name, group_order=int(N), base=base, helpers=[len(u) for u in U], shortcuts_symmetries=len(gens),
                types=[key for key, _, _ in R], script_lines=len(script), choices_to_refute=leaves[0], build_seconds=round(time.time() - t0))
    json.dump(info, open(os.path.join(WORK, name + ".json"), "w")); return info

def table_sha(L): return hashlib.sha256("\n".join(" ".join(map(str, l)) for l in L.tolist()).encode()).hexdigest()

def type_shas(L, r):
    """The two ways the certificate folders hash "this table with this map": erdos1159-certify, then erdos1159-order3."""
    return [hashlib.sha256(I.text(L, np.array(r)).encode()).hexdigest(),
            hashlib.sha256("\n".join(" ".join(map(str, map(int, v))) for v in list(L) + [r]).encode()).hexdigest()]

def read_cert(name):
    """What the certificate file itself says: the table's hash and the listed types, as maps."""
    ls = open(os.path.join(WORK, name + ".cert")).read().split("\n"); h = list(map(int, ls[0].split())); n = h[0]
    oR = 2 + n + sum(h[1:6]); L = np.array([list(map(int, l.split())) for l in ls[2:2 + n]])
    return L, [list(map(int, l.split())) for l in ls[oR:oR + h[6]]], hashlib.sha256("\n".join(ls).encode()).hexdigest()

def rows(): return [json.loads(l) for l in open(OUT)] if os.path.exists(OUT) else []

def one(name):
    t0 = time.time()
    if not os.path.exists(os.path.join(WORK, name + ".cert")): build(name)
    info = json.load(open(os.path.join(WORK, name + ".json"))); L, R, sha = read_cert(name); stem = f"erdos1159-complete/work/{name}"
    p = subprocess.run(["lake", "env", "lean", "--run", "erdos1159-complete/CheckComplete.lean", stem], cwd=ROOT, env=ENV, capture_output=True, text=True, creationflags=PRIO)
    last = [l for l in p.stdout.split("\n") if l.strip()][-1:] or [""]
    want = f"{stem} COMPLETE order 16 points 273 group-order {info['group_order']} types {len(R)} "
    ok = p.returncode == 0 and last[0].startswith(want)
    return dict(plane=name, result="COMPLETE" if ok else "FAILED", table_sha256=table_sha(L), cert_sha256=sha, group_order=info["group_order"],
                types=info["types"], type_sha256=[type_shas(L, r) for r in R],
                lean=last[0][len(stem) + 1:][:300], seconds=round(time.time() - t0))

def coverage():
    have = {}
    for r in rows(): have[r["plane"]] = None if r["plane"] in have else r             # a repeated row counts as no row
    ver = {}
    for f, d in (("certs_lean.jsonl", "erdos1159-certify"), ("certs3.jsonl", "erdos1159-order3")):
        for l in open(os.path.join(ROOT, d, f)):
            r = json.loads(l)
            if r.get("result") == "VERIFIED" and r.get("cap", 4) == 4 and r.get("order", r.get("plane_order")) == 16: ver.setdefault((r["plane"], r["type"]), set()).add((d, r["inst_sha256"]))
    bad = []
    for name in PLANES:
        r = have.get(name); L = S.load(name)
        if not r or r["result"] != "COMPLETE": bad.append((name, "no COMPLETE row")); continue
        if r["table_sha256"] != table_sha(L): bad.append((name, "plane table changed")); continue
        now = {key: type_shas(L, g) for key, k, g in types(name, L)}
        if list(now) != r["types"] or list(now.values()) != r["type_sha256"]: bad.append((name, "type list changed")); continue
        miss = [key for key in r["types"] if not {("erdos1159-certify", now[key][0]), ("erdos1159-order3", now[key][1])} & ver.get((name, key), set())]
        if miss: bad.append((name, f"types without a VERIFIED no-cap-set row: {miss}"))
    extra = sorted(set(have) - set(PLANES))
    print("planes:", len(PLANES), "| complete, with every relied-on type verified:", len(PLANES) - len(bad), "| problems:", bad, "| rows for other planes:", extra)
    print("types relied on:", sum(len(have[n]["types"]) for n in PLANES if have.get(n)), "| group orders:", {n: have[n]["group_order"] for n in PLANES if have.get(n)})
    return 1 if bad else 0

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "build":
        for name in sys.argv[2:]: print(build(name), flush=True)
    elif cmd == "run":
        subprocess.run(["lake", "build", "LeanMathLab.Erdos1159.Complete"], cwd=ROOT, env=ENV, check=True)
        done = {r["plane"] for r in rows() if r["result"] == "COMPLETE"}; todo = [n for n in (sys.argv[3:] or PLANES) if n not in done]
        with F.ThreadPoolExecutor(int(sys.argv[2])) as ex:
            for f in F.as_completed({ex.submit(one, n): n for n in todo}):
                try: r = f.result()
                except BaseException as e: print("ERROR", repr(e)[:300], flush=True); continue          # no row: coverage reports the plane as missing
                open(OUT, "a", newline="\n").write(json.dumps(r) + "\n"); print(r["plane"], r["result"], r["lean"], r["seconds"], "s", flush=True)
        sys.exit(coverage())
    elif cmd == "coverage": sys.exit(coverage())
