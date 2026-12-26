"""Compare the clean-room run with our own order-3 verdicts. Written by the Claude session; never shown to Codex.
py -3.11 compare.py RUN_DIR KEY_JSON LAB_DIR      exit 0 only if every instance was reached and agrees."""
import collections, json, os, sys
RUN, KEY, LAB = sys.argv[1:4]
key = json.load(open(KEY)); assert len(key) == 43 and sum(v["kind"] == "open" for v in key.values()) == 40
ours = {(r["plane"], r["type"]): r["verdict"] for r in map(json.loads, open(os.path.join(LAB, "erdos1159", "order3.jsonl")))}
assert len(ours) == 43, len(ours)
runner = collections.defaultdict(list)
for r in map(json.loads, open(os.path.join(RUN, "runner_log.jsonl"))): runner[r["instance"]].append(r)
res = collections.defaultdict(list)
for r in map(json.loads, open(os.path.join(RUN, "results.jsonl"))): res[r["instance"]].append(r)

def raw(inst):
    rows = [list(map(int, l.split())) for l in open(os.path.join(RUN, "sources", "instances", inst + ".txt")).read().strip().splitlines()]
    assert rows[0] == [273, 17] and len(rows) == 275 and all(len(r) == 17 for r in rows[1:274]) and sorted(rows[274]) == list(range(273))
    return rows[1:274], rows[274]

def orbit(p, g): return sorted({p, g[p], g[g[p]]})

def cover(inst, L, g, answer):
    """Recheck the case log against the raw file: the split line is a real line, the listed orbits are exactly the orbits of g
    meeting it, case i includes orbit i and excludes exactly orbits 1..i-1, and (for NO) every case is EXHAUSTED."""
    rows = [json.loads(l) for l in open(os.path.join(RUN, "cases", inst + ".txt"))]; h, cs = rows[0], rows[1:]
    assert h["instance"] == inst and sorted(h["line"]) == sorted(L[h["line_index"]])
    orbs = h["ordered_orbits"]; assert all(o == orbit(o[0], g) for o in orbs) and len({tuple(o) for o in orbs}) == len(orbs)
    assert {p for o in orbs for p in o} == {q for p in h["line"] for q in orbit(p, g)}
    assert len(cs) == len(orbs) and [c["case"] for c in cs] == list(range(1, len(orbs) + 1))
    for i, c in enumerate(cs): assert c["include"] == orbs[i] and c["exclude"] == orbs[:i]
    st = collections.Counter(c["status"] for c in cs)
    if answer == "NO": assert set(st) == {"EXHAUSTED"}, st
    return len(cs), sum(c.get("nodes", 0) for c in cs)

agree = disagree = notreached = 0; cases = nodes = 0; secs = 0.0; table = []
for inst in sorted(key):
    k = key[inst]; want = ours[(k["plane"], k["type"])]
    assert (want == "SAT") == (k["kind"] == "control")
    ok = [r for r in runner[inst] if r["status"] == "ok"]
    if len(ok) != 1 or len(res[inst]) != 1:
        notreached += 1; table.append((inst, k, want, "NOT REACHED", [r["status"] for r in runner[inst]])); continue
    r = res[inst][0]; L, g = raw(inst); n, nd = cover(inst, L, g, r["answer"]); secs += ok[0]["wall_seconds"]
    if r["answer"] == "YES":
        Z = set(r["set"]); assert len(Z) == len(r["set"]) and {g[p] for p in Z} == Z
        hits = collections.Counter(len(Z & set(l)) for l in L); assert min(hits) >= 1 and max(hits) <= 4, hits
    else:
        assert r["answer"] == "NO" and r["searched"] == r["cases"] == n; cases += n; nodes += nd
    same = (r["answer"] == "YES") == (want == "SAT"); agree += same; disagree += not same
    table.append((inst, k, want, r["answer"], dict(cases=n, nodes=nd, wall=ok[0]["wall_seconds"], peak_mib=ok[0]["peak_mib"])))
for t in table: print(t[0], t[1]["plane"], t[1]["type"], t[1]["kind"], "ours", t[2], "| clean room", t[3], t[4])
no_open = sum(1 for t in table if t[1]["kind"] == "open" and t[3] == "NO"); yes_ctl = sum(1 for t in table if t[1]["kind"] == "control" and t[3] == "YES")
print(json.dumps(dict(instances=len(table), agree=agree, disagree=disagree, not_reached=notreached, open_types_NO=no_open, of_open=40,
                      controls_YES=yes_ctl, of_controls=3, cases_in_NO=cases, nodes_in_NO=nodes, wall_seconds_sum=round(secs))))
sys.exit(0 if agree == 43 and no_open == 40 and yes_ctl == 3 else 1)
