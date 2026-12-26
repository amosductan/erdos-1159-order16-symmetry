import LeanMathLab.Erdos1159.Complete
open Erdos1159

/-! Checks that a list of symmetries of one plane is complete.
`lake env lean --run erdos1159-complete/CheckComplete.lean STEM`

STEM.cert holds the plane, four base points, helper symmetries for each base point, further symmetries used as
shortcuts, the list `R` of symmetry types, a list of deductions, a script of shortcut hints, and one line per
product of helpers. None of it is trusted. `main` can print COMPLETE only after building a value of type
`PLift (Complete L R)`, which needs an actual proof made from the rules in `LeanMathLab/Erdos1159/Complete.lean`. -/

def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

instance {p : Prop} : Nonempty (IO (PLift p)) := ⟨throw (IO.userError "")⟩

def nums (s : String) : IO (Array Nat) := do
  let mut out := #[]
  for t in s.splitOn " " do
    if t ≠ "" then
      match t.toNat? with
      | some v => out := out.push v
      | none => fail s!"bad number {t}"
  return out

/-- Lookup tables: the line through two points, and the point on two lines. Not trusted. -/
def tables (L : Tab) : Array Nat × Array Nat := Id.run do
  let n := L.size
  let mut J := Array.replicate (n * n) 0
  let mut thru : Array (List Nat) := Array.replicate n []
  for i in [0:n] do
    let l := ln L i
    for a in l do
      thru := thru.modify a (i :: ·)
      for b in l do
        if a ≠ b then J := J.setIfInBounds (a * n + b) i
  let mut M := Array.replicate (n * n) 0
  for p in [0:n] do
    for i in thru.getD p [] do
      for k in thru.getD p [] do
        if i ≠ k then M := M.setIfInBounds (i * n + k) p
  return (J, M)

/-- A symmetry of the plane, with the proof. -/
abbrev El (L : Tab) := { a : Array Nat // a.size = L.size ∧ Col L (ap a) }

def loadCol (L : Tab) (J : Array Nat) (a : Array Nat) : IO (El L) := do
  let n := L.size
  let mut b := Array.replicate n 0
  for p in [0:n] do b := b.setIfInBounds (ap a p) p
  let js := L.map fun l => match l with
    | p0 :: p1 :: _ => J.getD (ap a p0 * n + ap a p1) 0
    | _ => 0
  if h : a.size = L.size ∧ ColOk L a b js then return ⟨a, h.1, col_of_ok h.2⟩ else fail "NOT-A-SYMMETRY"

/-- Helpers for one base point: symmetries that keep the earlier base points `fix` where they are. -/
def loadU (L : Tab) (J : Array Nat) (fix : List Nat) : List String →
    IO { us : List (Array Nat) // ∀ u ∈ us, (u.size = L.size ∧ Col L (ap u)) ∧ ∀ a ∈ fix, ap u a = a }
  | [] => pure ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | s :: rest => do
    let e ← loadCol L J (← nums s)
    let ⟨us, h⟩ ← loadU L J fix rest
    if hf : ∀ a ∈ fix, ap e.1 a = a then
      return ⟨e.1 :: us, fun u hu => (List.mem_cons.mp hu).elim (fun q => q ▸ ⟨e.2, hf⟩) (h u)⟩
    else fail "a helper moves an earlier base point"

structure Ctx where
  L : Tab
  hP : Pl L
  J : Array Nat
  M : Array Nat
  prog : List Step
  syms : Array (El L)
  script : Array String
  pos : IO.Ref Nat
  stat : IO.Ref (Nat × Nat × Nat)            -- splits, full choices refuted, shortcuts used

/-- A value `v` for which "no symmetry sends `p` to `v`" is already proved. -/
structure Done (L : Tab) (x : Array Nat) (p : Nat) where
  v : Nat
  pf : NoCol L (x.setIfInBounds p v)

def MapsOk (L : Tab) (g y y0 : Array Nat) : Prop :=
  ∀ q, q < y0.size → val L.size y0 q < L.size → val L.size y q < L.size ∧ ap g (val L.size y q) = val L.size y0 q

instance (L : Tab) (g y y0 : Array Nat) : Decidable (MapsOk L g y y0) := by unfold MapsOk; infer_instance

/-- Try "`p` is off the line through `a` and `b` but `v` is on the line through their images". -/
def pruneLine (L : Tab) (hP : Pl L) (x : Array Nat) (p v : Nat) (hp : p < x.size ∧ p < L.size) :
    List (Nat × Nat × Nat × Nat) → Option (PLift (NoCol L (x.setIfInBounds p v)))
  | [] => none
  | (a, b, i, j) :: rest =>
    if h : a ≠ b ∧ a ∈ ln L i ∧ b ∈ ln L i ∧ p ∉ ln L i ∧ val L.size x a < L.size ∧ val L.size x b < L.size ∧
        val L.size x a ∈ ln L j ∧ val L.size x b ∈ ln L j ∧ v ∈ ln L j then
      some ⟨noCol_line hP hp.1 hp.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
        h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2⟩
    else pruneLine L hP x p v hp rest

def pairsOf (c : Ctx) (x : Array Nat) : List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | a :: rest =>
    let n := c.L.size
    rest.map (fun b => (a, b, c.J.getD (a * n + b) 0, c.J.getD (val n x a * n + val n x b) 0)) ++ pairsOf c x rest

mutual

/-- No symmetry agrees with `x`. `todo` lists the base points that have no image yet. -/
partial def prove (c : Ctx) (x inv : Array Nat) (todo known : List Nat) : IO (PLift (NoCol c.L x)) := do
  match todo with
  | [] =>
    match run c.L c.hP c.J c.M c.prog inv x with
    | some (.bad pf) =>
      c.stat.modify fun (a, b, d) => (a, b + 1, d)
      return ⟨pf⟩
    | _ => fail "a full choice of images was not refuted: the symmetries given are not all of them, or the file is wrong"
  | p :: rest =>
    if hp : p < x.size ∧ p < c.L.size then
      let r ← branch c x inv p rest known hp (fun _ => False)
      return ⟨noCol_of_all hp.2 fun v hv => (r.down v hv).resolve_left id⟩
    else fail "bad base point"

/-- For every point `v`: `ok v`, or no symmetry agreeing with `x` sends `p` to `v`. Reads one line of hints. -/
partial def branch (c : Ctx) (x inv : Array Nat) (p : Nat) (rest known : List Nat) (hp : p < x.size ∧ p < c.L.size)
    (ok : Nat → Prop) [DecidablePred ok] :
    IO (PLift (∀ v, v < c.L.size → ok v ∨ NoCol c.L (x.setIfInBounds p v))) := do
  let k ← c.pos.get
  c.pos.set (k + 1)
  let some line := c.script[k]? | fail "script ended early"
  let t ← nums line
  let mut hg : Array Nat := Array.replicate c.L.size c.syms.size
  let mut hv : Array Nat := Array.replicate c.L.size c.L.size
  for i in [0:t.size / 3] do
    hg := hg.setIfInBounds (t.getD (3 * i) 0) (t.getD (3 * i + 1) 0)
    hv := hv.setIfInBounds (t.getD (3 * i) 0) (t.getD (3 * i + 2) 0)
  c.stat.modify fun (a, b, d) => (a + 1, b, d)
  loop c x inv p rest known hp ok hg hv (pairsOf c x known) 0 ⟨fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (Array.replicate c.L.size none)

partial def loop (c : Ctx) (x inv : Array Nat) (p : Nat) (rest known : List Nat) (hp : p < x.size ∧ p < c.L.size)
    (ok : Nat → Prop) [DecidablePred ok] (hg hv : Array Nat) (pairs : List (Nat × Nat × Nat × Nat)) (v : Nat)
    (acc : PLift (∀ v', v' < v → ok v' ∨ NoCol c.L (x.setIfInBounds p v')))
    (done : Array (Option (Done c.L x p))) :
    IO (PLift (∀ v', v' < c.L.size → ok v' ∨ NoCol c.L (x.setIfInBounds p v'))) := do
  if hvn : v < c.L.size then
    let (one, done) ← (do
      if h : ok v then return (⟨Or.inl h⟩, done)
      if hy : inv.getD v c.L.size ≠ p ∧ inv.getD v c.L.size < c.L.size ∧ val c.L.size x (inv.getD v c.L.size) = v then
        return (⟨Or.inr (noCol_inj hp.1 hp.2 hy.1 hy.2.1 hvn hy.2.2)⟩, done)
      if let some r := pruneLine c.L c.hP x p v hp pairs then return (⟨Or.inr r.down⟩, done)
      if hg.getD v c.syms.size < c.syms.size then
        match c.syms[hg.getD v c.syms.size]?, done.getD (hv.getD v c.L.size) none with
        | some g, some d =>
          let y0 := x.setIfInBounds p d.v
          let y := x.setIfInBounds p v
          if hm : MapsOk c.L g.1 y y0 then
            c.stat.modify fun (a, b, e) => (a, b, e + 1)
            return (⟨Or.inr (noCol_sym g.2.2 hm d.pf)⟩, done)
          else fail "a shortcut does not fit"
        | _, _ => fail "a shortcut points at a case that was not proved"
      let r ← prove c (x.setIfInBounds p v) (inv.setIfInBounds v p) rest (p :: known)
      return (⟨Or.inr r.down⟩, done.setIfInBounds v (some ⟨v, r.down⟩))
      : IO (PLift (ok v ∨ NoCol c.L (x.setIfInBounds p v)) × Array (Option (Done c.L x p))))
    loop c x inv p rest known hp ok hg hv pairs (v + 1)
      ⟨fun v' h' => if e : v' = v then e ▸ one.down else acc.down v' (by omega)⟩ done
  else return ⟨fun v' h' => acc.down v' (by omega)⟩

end

/-- One stage: every symmetry fixing the points `bs` sends `b` to a point that a helper in `us` sends back. -/
def level (c : Ctx) (bs : List Nat) (b : Nat) (rest : List Nat) (us : List (Array Nat)) :
    IO (PLift (LevelOK c.L bs b us)) := do
  let x := fixCase c.L.size bs
  if hp : b < x.size ∧ b < c.L.size then
    let r ← branch c x x b rest bs hp (fun v => ∃ u ∈ us, ap u v = b)
    return ⟨levelOK_of hp.2 r.down⟩
  else fail "bad base point"

partial def forallM {α : Type} {P : α → Prop} (f : (a : α) → Nat → IO (PLift (P a))) :
    (l : List α) → Nat → IO (PLift (∀ a ∈ l, P a))
  | [], _ => pure ⟨fun _ h => absurd h List.not_mem_nil⟩
  | a :: as, k => do
    let r ← f a k
    let rs ← forallM f as (k + 1)
    return ⟨fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ r.down) (rs.down b)⟩

/-- One product `w` of helpers: order 1 or 2, or the line gives a power, a listed type and a conjugating symmetry. -/
def checkProd (L : Tab) (hP : Pl L) (R U1 U2 U3 U4 : List (Array Nat))
    (h1 : ∀ u ∈ U1, u.size = L.size ∧ Col L (ap u)) (h2 : ∀ u ∈ U2, u.size = L.size ∧ Col L (ap u))
    (h3 : ∀ u ∈ U3, u.size = L.size ∧ Col L (ap u)) (h4 : ∀ u ∈ U4, u.size = L.size ∧ Col L (ap u))
    (line : String) (w : Array Nat) : IO (PLift (TameA L R w)) := do
  let t ← nums line
  if t.size = 1 then
    if h : Ord2 L w then return ⟨tameA_of_ord2 h⟩ else fail "a product marked as order 1 or 2 is not"
  else
    match hr : R[t.getD 1 0]?, e1 : U1[t.getD 2 0]?, e2 : U2[t.getD 3 0]?, e3 : U3[t.getD 4 0]?, e4 : U4[t.getD 5 0]? with
    | some r, some v1, some v2, some v3, some v4 =>
      let m1 := h1 v1 (List.mem_of_getElem? e1)
      let m2 := h2 v2 (List.mem_of_getElem? e2)
      let m3 := h3 v3 (List.mem_of_getElem? e3)
      let m4 := h4 v4 (List.mem_of_getElem? e4)
      let k2 : Col L (ap (cmp v2 v1)) := col_cmp hP m2.2 m1.2 m1.1
      let k3 : Col L (ap (cmp v3 (cmp v2 v1))) := col_cmp hP m3.2 k2 (by rw [size_cmp]; exact m1.1)
      let k4 : Col L (ap (cmp v4 (cmp v3 (cmp v2 v1)))) := col_cmp hP m4.2 k3 (by rw [size_cmp, size_cmp]; exact m1.1)
      if h : TameOk L w r (cmp v4 (cmp v3 (cmp v2 v1))) (t.getD 0 0) then
        return ⟨tameA_of_ok (List.mem_of_getElem? hr) k4 h⟩
      else fail "a product's power is not the stated conjugate of the stated type"
    | _, _, _, _, _ => fail "bad index in a product line"

def parseStep (s : String) : IO Step := do
  match s.splitOn " " with
  | "D" :: rest =>
    match rest.map String.toNat! with
    | [xq, a, b, c, d, i, k] => return .D xq a b c d i k
    | _ => fail "bad D step"
  | "K" :: rest =>
    match rest.map String.toNat! with
    | [a, b, c, i] => return .K a b c i
    | _ => fail "bad K step"
  | _ => fail s!"bad step {s}"

def main (args : List String) : IO UInt32 := do
  let [stem] := args | IO.println "usage: STEM"; return 2
  try
    let ls ← IO.FS.lines (stem ++ ".cert")
    let hd ← nums (ls.getD 0 "")
    let #[n, n1, n2, n3, n4, nG, nR, nProg, nScript, nProd] := hd | fail "bad header"
    let #[b1, b2, b3, b4] ← nums (ls.getD 1 "") | fail "bad base"
    let sect (a k : Nat) : List String := (ls.extract a (a + k)).toList
    let L : Tab := ← (sect 2 n).toArray.mapM fun s => do return (← nums s).toList
    let q := (ln L 0).length - 1
    let o1 := 2 + n; let o2 := o1 + n1; let o3 := o2 + n2; let o4 := o3 + n3
    let oG := o4 + n4; let oR := oG + nG; let oP := oR + nR; let oS := oP + nProg; let oW := oS + nScript
    if ls.size < oW + nProd then fail "file too short"
    if hpl : IsPlane ⟨L.toList, []⟩ q then
      let hP : Pl L := Pl.of_isPlane hpl
      let (J, M) := tables L
      let ⟨U1, p1⟩ ← loadU L J [] (sect o1 n1)
      let ⟨U2, p2⟩ ← loadU L J [b1] (sect o2 n2)
      let ⟨U3, p3⟩ ← loadU L J [b1, b2] (sect o3 n3)
      let ⟨U4, p4⟩ ← loadU L J [b1, b2, b3] (sect o4 n4)
      let syms ← (sect oG nG).toArray.mapM fun s => do loadCol L J (← nums s)
      let R : List (Array Nat) ← (sect oR nR).mapM nums
      let prog ← (sect oP nProg).mapM parseStep
      let c : Ctx := { L, hP, J, M, prog, syms, script := ls.extract oS oW, pos := ← IO.mkRef 0, stat := ← IO.mkRef (0, 0, 0) }
      let l1 ← level c [] b1 [b2, b3, b4] U1
      let l2 ← level c [b1] b2 [b3, b4] U2
      let l3 ← level c [b1, b2] b3 [b4] U3
      let l4 ← level c [b1, b2, b3] b4 [] U4
      unless (← c.pos.get) = nScript do fail "script has lines left over"
      let x0 := fixCase L.size [b1, b2, b3, b4]
      let some (.next y pf) := run L hP J M prog x0 x0 | fail "the four base points do not pin down the plane"
      if hy : ∀ p, p < L.size → val L.size y p = p then
        let C : Chain L b1 b2 b3 b4 U1 U2 U3 U4 := {
          l1 := l1.down, l2 := l2.down, l3 := l3.down, l4 := l4.down
          rigid := fun h hc hfix p hp => by
            have := pf h hc (agrees_fixCase hfix) p (by rw [hy p hp]; exact hp)
            rw [this, hy p hp]
          c1 := fun u hu => (p1 u hu).1.2
          c2 := fun u hu => ⟨(p2 u hu).1.2, (p2 u hu).2 b1 (by simp)⟩
          c3 := fun u hu => ⟨(p3 u hu).1.2, (p3 u hu).2 b1 (by simp), (p3 u hu).2 b2 (by simp)⟩
          c4 := fun u hu => ⟨(p4 u hu).1.2, (p4 u hu).2 b1 (by simp), (p4 u hu).2 b2 (by simp), (p4 u hu).2 b3 (by simp)⟩ }
        let (splits, leaves, cuts) ← c.stat.get
        IO.println s!"{stem} symmetries-pinned-down group-order {n1 * n2 * n3 * n4} splits {splits} choices-refuted {leaves} shortcuts {cuts}"
        (← IO.getStdout).flush
        if nProd ≠ n1 * n2 * n3 * n4 then fail "wrong number of product lines"
        let cnt ← IO.mkRef 0
        let chk := checkProd L hP R U1 U2 U3 U4 (fun u hu => (p1 u hu).1) (fun u hu => (p2 u hu).1)
          (fun u hu => (p3 u hu).1) (fun u hu => (p4 u hu).1)
        let T ← forallM (P := fun u1 => ∀ u2 ∈ U2, ∀ u3 ∈ U3, ∀ u4 ∈ U4, TameA L R (cmp u4 (cmp u3 (cmp u2 u1))))
          (fun u1 i1 => forallM (P := fun u2 => ∀ u3 ∈ U3, ∀ u4 ∈ U4, TameA L R (cmp u4 (cmp u3 (cmp u2 u1))))
            (fun u2 i2 => forallM (P := fun u3 => ∀ u4 ∈ U4, TameA L R (cmp u4 (cmp u3 (cmp u2 u1))))
              (fun u3 i3 => forallM (P := fun u4 => TameA L R (cmp u4 (cmp u3 (cmp u2 u1))))
                (fun u4 i4 => do
                  let k ← cnt.modifyGet fun k => (k + 1, k + 1)
                  if k % 100000 = 0 then IO.println s!"{stem} products {k}"; (← IO.getStdout).flush
                  chk (ls.getD (oW + ((i1 * n2 + i2) * n3 + i3) * n4 + i4) "") (cmp u4 (cmp u3 (cmp u2 u1))))
                U4 0) U3 0) U2 0) U1 0
        let _proof : PLift (Complete L R) := ⟨complete_of_chain hP C (fun u hu => by
          rcases hu with hu | hu | hu | hu
          · exact (p1 u hu).1.1
          · exact (p2 u hu).1.1
          · exact (p3 u hu).1.1
          · exact (p4 u hu).1.1) T.down⟩
        IO.println s!"{stem} COMPLETE order {q} points {n} group-order {n1 * n2 * n3 * n4} types {nR} splits {splits} choices-refuted {leaves} shortcuts {cuts}"
        return 0
      else fail "the four base points do not pin down the plane"
    else fail "NOT-A-PLANE"
  catch e =>
    IO.println s!"{stem} FAILED {e}"
    return 1
