"""Pilot: one order-2 type with a counting solver (OR-tools CP-SAT). py -3.11 cpsat.py PLANE TYPE DEPTH SECONDS WORKERS
DEPTH = positions of the symmetry-breaking comparison per symmetry (0 = none), as in pilot.py."""
import sys, time, numpy as np
from ortools.sat.python import cp_model
import pilot as P
name, c, depth, secs, workers = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
U, Q = P.setup(name, c); m = U.shape[1]; M = cp_model.CpModel(); x = [M.NewBoolVar(f"x{o}") for o in range(m)]
for row in U:
    e = sum(int(w) * x[o] for o, w in enumerate(row) if w); M.Add(e >= 1); M.Add(e <= 4)
if depth:
    order = np.argsort(-U.sum(axis=0), kind="stable"); nv, C = P.lex(Q, order, depth, m, True); aux = {}
    def lit(v):
        a = abs(v)
        if a <= m: b = x[a - 1]
        else: b = aux.setdefault(a, M.NewBoolVar(f"e{a}"))
        return b if v > 0 else b.Not()
    for k in C: M.AddBoolOr([lit(v) for v in k])
s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = secs; s.parameters.num_workers = workers
t = time.time(); r = s.Solve(M)
print(name, c, "depth", depth, "workers", workers, "result", {cp_model.INFEASIBLE: "NO SET", cp_model.OPTIMAL: "SET EXISTS", cp_model.FEASIBLE: "SET EXISTS"}.get(r, "timeout" if r == cp_model.UNKNOWN else s.StatusName(r)), round(time.time() - t, 1), "s", flush=True)
