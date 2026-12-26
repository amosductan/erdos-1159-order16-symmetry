import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
open Std.Sat Std.Tactic.BVDecide

/-- Read a DIMACS file into Lean's CNF type (DIMACS variable v becomes atom v-1).
Assumes ONE CLAUSE PER LINE, as certify.py writes them; a clause wrapped over two lines would be misread. -/
def readCnf (path : System.FilePath) : IO (CNF Nat) := do
  let mut f : CNF Nat := CNF.empty
  for line in (← IO.FS.lines path) do
    if line.isEmpty || line.startsWith "p" || line.startsWith "c" then continue
    let mut lits : List (Literal Nat) := []
    for tok in line.splitOn " " do
      if tok = "" then continue
      match tok.toInt? with
      | some i => if i ≠ 0 then lits := lits ++ [((Int.natAbs i) - 1, decide (i > 0))]
      | none => throw (IO.userError s!"bad token {tok}")
    f := f.add (CNF.Clause.ofLiterals lits)
  return f

/-- `LRAT.check_sound` proves: if this prints UNSAT-VERIFIED, the formula has no satisfying assignment. -/
def main (args : List String) : IO UInt32 := do
  let mut bad : UInt32 := 0
  for a in args do
    let cnf ← readCnf (a ++ ".cnf")
    let proof ← LRAT.loadLRATProof (a ++ ".lrat")
    let ok := LRAT.check proof cnf
    IO.println s!"{a} clauses {cnf.clauses.size} steps {proof.size} {if ok then "UNSAT-VERIFIED" else "REJECTED"}"
    if !ok then bad := 1
  return bad
