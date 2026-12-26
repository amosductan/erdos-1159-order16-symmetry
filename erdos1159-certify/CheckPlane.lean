import LeanMathLab.Erdos1159.Plane
open Erdos1159

/-! `lake env lean --run erdos1159-certify/CheckPlane.lean STEM...`
For each STEM.inst (same format as for Check1159.lean) evaluates the definitions `Erdos1159.IsPlane` and
`Erdos1159.IsSymmetry` on the table and the map, and prints the answers. No solver, no proof file.
When the line table is identical to the previous file's, the plane answer is reused. -/

def nums (s : String) : IO (List Nat) :=
  (s.splitOn " ").filter (· ≠ "") |>.mapM fun t =>
    match t.toNat? with
    | some v => pure v
    | none => throw (IO.userError s!"bad number {t}")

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

def main (args : List String) : IO UInt32 := do
  let mut bad : UInt32 := 0
  let mut prev : List (List Nat) := []
  let mut prevOk := false
  for stem in args do
    try
      let (_, I, _) ← readInst (stem ++ ".inst")
      let q := (I.lines.headD []).length - 1
      let pl := if I.lines == prev then prevOk else decide (IsPlane I q)
      prev := I.lines; prevOk := pl
      let sy := decide (IsSymmetry I)
      IO.println s!"{stem} order {q} plane {pl} symmetry {sy}"
      if !(pl && sy) then bad := 1
    catch e => IO.println s!"{stem} ERROR {e}"; bad := 1
  return bad
