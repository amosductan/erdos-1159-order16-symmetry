import LeanMathLab.Erdos1159.Encode
import Std.Tactic.BVDecide.LRAT.Parser
open Std.Sat Std.Tactic.BVDecide Erdos1159

/-! Runner for `Erdos1159.no_capset_of_check`.
`lake env lean --run erdos1159-certify/Check1159.lean CADICAL STEM...`
For each STEM it reads STEM.inst, builds the formula with `Erdos1159.encode` (the function the theorem is about),
has CaDiCaL write a proof, and runs `LRAT.check` on that proof and that formula. The .cnf and .lrat files are only
a message to and from the solver; a wrong one can cause REJECTED, never a wrong VERIFIED. -/

def nums (s : String) : IO (List Nat) :=
  (s.splitOn " ").filter (· ≠ "") |>.mapM fun t =>
    match t.toNat? with
    | some v => pure v
    | none => throw (IO.userError s!"bad number {t}")

/-- STEM.inst: line 1 `cap n`; then n lines, one plane line each; then the map `g`; then the lines to encode. -/
def readInst (path : System.FilePath) : IO (Nat × Inst × List Nat) := do
  let ls := (← IO.FS.lines path).toList.filter (· ≠ "")
  match ls with
  | hd :: rest =>
    let [cap, n] ← nums hd | throw (IO.userError "bad header")
    if rest.length ≠ n + 2 then throw (IO.userError "wrong number of rows")
    let lines ← (rest.take n).mapM nums
    let g ← nums (rest.getD n "")
    let reps ← nums (rest.getD (n + 1) "")
    return (cap, { lines := lines, g := g }, reps)
  | [] => throw (IO.userError "empty file")

/-- Every line has `q + 1` points, there are `q*q + q + 1` lines and as many points, and every two different
points lie on exactly one line. Returns `q` and, for each pair of points, the line through them. -/
def planeCheck (I : Inst) : Option (Nat × Array Nat) := Id.run do
  let n := I.lines.length
  let q := (I.lines.headD []).length - 1
  if q < 2 || n ≠ q * q + q + 1 then return none
  let mut cnt : Array Nat := Array.replicate (n * n) 0
  let mut lineOf : Array Nat := Array.replicate (n * n) 0
  let mut li := 0
  for l in I.lines do
    if l.length ≠ q + 1 || l.any (· ≥ n) then return none
    for a in l do
      for b in l do
        if a ≠ b then
          cnt := cnt.modify (a * n + b) (· + 1)
          lineOf := lineOf.set! (a * n + b) li
    li := li + 1
  for a in [0:n] do
    for b in [0:n] do
      if cnt[a * n + b]! ≠ (if a = b then 0 else 1) then return none
  for l in I.lines do                       -- no point listed twice on a line
    if l.eraseDups.length ≠ l.length then return none
  return some (q, lineOf)

/-- `g` moves the points among themselves one-to-one and sends every line onto a line. Returns its order. -/
def symCheck (I : Inst) (lineOf : Array Nat) : Option Nat := Id.run do
  let n := I.lines.length
  if I.g.length ≠ n || I.g.any (· ≥ n) || I.g.eraseDups.length ≠ n then return none
  for l in I.lines do
    match l.map I.perm with
    | a :: b :: rest =>
      let t := lineOf[a * n + b]!
      if rest.any (fun c => lineOf[a * n + c]! ≠ t) then return none
    | _ => return none
  let mut h := List.range n
  for k in [1:1000] do
    h := h.map I.perm
    if h == List.range n then return some k
  return none

def one (cad : String) (stem : String) : IO Bool := do
  let (cap, I, reps) ← readInst (stem ++ ".inst")
  let some (q, lineOf) := planeCheck I | IO.println s!"{stem} NOT-A-PLANE"; return false
  let some ord := symCheck I lineOf | IO.println s!"{stem} NOT-A-SYMMETRY"; return false
  let cnf := encode I cap reps
  IO.FS.writeFile (stem ++ ".cnf") cnf.dimacs
  let out ← IO.Process.output { cmd := cad, args := #["-q", "--lrat", "--no-binary", stem ++ ".cnf", stem ++ ".lrat"] }
  if out.exitCode ≠ 20 then
    IO.println s!"{stem} order {q} symmetry-order {ord} cap {cap} lines-encoded {(pick I reps).length} clauses {cnf.clauses.size} solver-exit {out.exitCode} NO-PROOF"
    return false
  let proof ← LRAT.loadLRATProof (stem ++ ".lrat")
  let ok := LRAT.check proof cnf
  IO.println s!"{stem} order {q} symmetry-order {ord} cap {cap} lines-encoded {(pick I reps).length} clauses {cnf.clauses.size} proof-steps {proof.size} {if ok then "VERIFIED" else "REJECTED"}"
  return ok

def main (args : List String) : IO UInt32 := do
  match args with
  | cad :: stems =>
    let mut bad : UInt32 := 0
    for s in stems do
      let ok ← try one cad s catch e => do IO.println s!"{s} ERROR {e}"; pure false
      if !ok then bad := 1
    return bad
  | [] => IO.println "usage: CADICAL STEM..."; return 2
