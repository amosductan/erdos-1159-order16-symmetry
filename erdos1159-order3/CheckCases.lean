import LeanMathLab.Erdos1159.Cases
import Std.Tactic.BVDecide.LRAT.Parser
open Std.Sat Std.Tactic.BVDecide Erdos1159

/-! Checks one order-3 symmetry type of Erdos #1159 from start to finish.
`lake env lean --run erdos1159-order3/CheckCases.lean CADICAL STEM`

STEM.tree holds the plane, the symmetry `g`, some further symmetries, and a script saying how to split into cases.
None of it is trusted. `prove` has the return type `IO (PLift (No I cap x))`: it can only return by building an actual proof
from the rules in `Cases.lean`, so a wrong script, solver or proof file causes an error, never a wrong VERIFIED.

Script, in the order visited:  `F p v l` force point p to v because of line l;  `B l` line l is broken;  `X p` split on p
(in first, then out);  `Y p h...` split by symmetries number h... ;  `L` hand the case to the solver. -/

def nums (s : String) : IO (List Nat) :=
  (s.splitOn " ").filter (· ≠ "") |>.mapM fun t =>
    match t.toNat? with
    | some v => pure v
    | none => throw (IO.userError s!"bad number {t}")

/-- Same test as in `../erdos1159-certify/Check1159.lean`: a projective plane of order `q`. -/
def planeCheck (I : Inst) : Option (Nat × Array Nat) := Id.run do
  let n := I.lines.length
  let q := (I.lines.headD []).length - 1
  if q < 2 || n ≠ q * q + q + 1 then return none
  let mut cnt : Array Nat := Array.replicate (n * n) 0
  let mut lineOf : Array Nat := Array.replicate (n * n) 0
  let mut li := 0
  for l in I.lines do
    if l.length ≠ q + 1 || l.any (· ≥ n) || l.eraseDups.length ≠ l.length then return none
    for a in l do
      for b in l do
        if a ≠ b then
          cnt := cnt.modify (a * n + b) (· + 1)
          lineOf := lineOf.set! (a * n + b) li
    li := li + 1
  for a in [0:n] do
    for b in [0:n] do
      if cnt[a * n + b]! ≠ (if a = b then 0 else 1) then return none
  return some (q, lineOf)

structure Ctx where
  I : Inst
  cap : Nat
  reps : List Nat
  syms : Array { h : Array Nat // IsSym I h }
  cad : String
  stem : String
  toks : IO.Ref (List String)
  stat : IO.Ref (Nat × Nat × Nat)            -- leaves, proof steps, symmetry splits

def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

instance {p : Prop} : Nonempty (IO (PLift p)) := ⟨throw (IO.userError "")⟩

/-- Line number `l`, with the proof that it is a line of the plane. -/
def line (I : Inst) (l : Nat) : IO { m : List Nat // m ∈ I.lines } :=
  match h : I.lines[l]? with
  | some m => pure ⟨m, List.mem_of_getElem? h⟩
  | none => fail "no such line"

partial def prove (c : Ctx) (x : Case) : IO (PLift (No c.I c.cap x)) := do
  let t :: rest ← c.toks.get | fail "script ended early"
  c.toks.set rest
  match t.splitOn " " with
  | ["F", p, v, l] =>
    let p := p.toNat!
    let v := v == "1"
    let ⟨m, hm⟩ ← line c.I l.toNat!
    if hb : bad c.cap (put c.I x p (!v)) m = true then
      let r ← prove c (put c.I x p v)
      return ⟨no_of_force p v hm hb r.down⟩
    else fail s!"not forced: {t}"
  | ["B", l] =>
    let ⟨m, hm⟩ ← line c.I l.toNat!
    if hb : bad c.cap x m = true then return ⟨no_of_bad hm hb⟩ else fail s!"not broken: {t}"
  | ["X", p] =>
    let p := p.toNat!
    let r1 ← prove c (put c.I x p true)
    let r0 ← prove c (put c.I x p false)
    return ⟨no_of_split p r1.down r0.down⟩
  | "Y" :: p :: hs =>
    let p := p.toNat!
    let ss ← hs.mapM fun k => match c.syms[k.toNat!]? with
      | some s => pure s
      | none => fail "no such symmetry"
    if hk : ∀ h ∈ ss.map (·.1), keeps x h = true then
      c.stat.modify fun (a, b, d) => (a, b, d + 1)
      let r1 ← prove c (put c.I x p true)
      let r0 ← prove c (putOut c.I x ((ss.map (·.1)).map (mp · p)))
      return ⟨no_of_sym p (ss.map (·.1)) (by
        intro h hh
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hh
        exact s.2) hk r1.down r0.down⟩
    else fail s!"symmetry does not respect the case: {t}"
  | ["L"] =>
    let cnf := caseCNF c.I c.cap c.reps x
    IO.FS.writeFile (c.stem ++ ".cnf") cnf.dimacs
    let out ← IO.Process.output { cmd := c.cad, args := #["-q", "--lrat", "--no-binary", c.stem ++ ".cnf", c.stem ++ ".lrat"] }
    if out.exitCode ≠ 20 then fail s!"solver exit {out.exitCode}: no proof for a case"
    let proof ← LRAT.loadLRATProof (c.stem ++ ".lrat")
    if h : LRAT.check proof cnf = true then
      let (a, b, d) ← c.stat.get
      c.stat.set (a + 1, b + proof.size, d)
      if (a + 1) % 25 = 0 then IO.println s!"{c.stem} leaves {a + 1} proof-steps {b + proof.size}"; (← IO.getStdout).flush
      return ⟨no_of_leaf c.reps proof h⟩
    else fail "proof REJECTED"
  | _ => fail s!"bad script line {t}"

/-- The whole check. Returning a value means there is a proof that no cap-`cap` set is carried to itself by `g`. -/
def whole (c : Ctx) : IO (PLift (¬ ∃ S, CapSet c.I c.cap S)) := do
  let r ← prove c (blank c.I.lines.length)
  unless (← c.toks.get).isEmpty do fail "script has lines left over"
  return ⟨no_capset_of_no_blank r.down⟩

def order (I : Inst) : Nat := Id.run do
  let n := I.lines.length
  let mut h := List.range n
  for k in [1:1000] do
    h := h.map I.perm
    if h == List.range n then return k
  return 0

def main (args : List String) : IO UInt32 := do
  let [cad, stem] := args | IO.println "usage: CADICAL STEM"; return 2
  try
    let ls := (← IO.FS.lines (stem ++ ".tree")).toList
    let hd :: rest := ls | fail "empty file"
    let [cap, n, k] ← nums hd | fail "bad header"
    let lines ← (rest.take n).mapM nums
    let rest := rest.drop n
    let g :: reps :: rest := rest | fail "short file"
    let I : Inst := { lines := lines, g := ← nums g }
    let reps ← nums reps
    let some (q, lineOf) := planeCheck I | fail "NOT-A-PLANE"
    let mut syms : Array { h : Array Nat // IsSym I h } := #[]
    for s in rest.take k do
      let h := (← nums s).toArray
      let js := lines.map fun l => match l with
        | a :: b :: _ => lineOf[mp h a * n + mp h b]!
        | _ => 0
      if hk : symOk I h js = true then syms := syms.push ⟨h, isSym_of_ok hk⟩ else fail "NOT-A-SYMMETRY (extra)"
    let gi := I.g.toArray                    -- g itself must be a symmetry of the plane too
    let js := lines.map fun l => match l with
      | a :: b :: _ => lineOf[mp gi a * n + mp gi b]!
      | _ => 0
    unless symOk I gi js do fail "NOT-A-SYMMETRY (g)"
    let c : Ctx := { I, cap, reps, syms, cad, stem, toks := ← IO.mkRef (rest.drop k), stat := ← IO.mkRef (0, 0, 0) }
    let _proof : PLift (¬ ∃ S, CapSet I cap S) ← whole c
    let (a, b, d) ← c.stat.get
    IO.println s!"{stem} order {q} symmetry-order {order I} cap {cap} symmetries {k} symmetry-splits {d} leaves {a} proof-steps {b} VERIFIED"
    return 0
  catch e => IO.println s!"{stem} FAILED {e}"; return 1
