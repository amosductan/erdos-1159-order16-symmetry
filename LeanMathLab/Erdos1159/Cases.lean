import LeanMathLab.Erdos1159.Encode

/-!
# Erdos #1159: proving "no such point set" by splitting into cases

`Encode.lean` turns the whole question into one formula. For symmetries of order 3 that formula is too hard, so
the question is split into cases. A case `x` records, for some points, "in the set" or "out of the set".
`No I cap x` says no point set of the required kind agrees with `x`. The rules below are the only ways to conclude `No`:

* `no_of_bad`    a line already has too many points in, or all its points out
* `no_of_split`  one point is either in or out, and both ways are impossible
* `no_of_force`  one of the two ways breaks a line at once, and the other is impossible
* `no_of_sym`    a point `p` can be moved by symmetries that respect the case: either some image of `p` is in (and then
                 `p` itself may be taken to be in) or all of them are out
* `no_of_leaf`   Lean's verified checker accepts a proof that the formula for the case has no solution
-/

open Std.Sat Std.Tactic.BVDecide

namespace Erdos1159

abbrev Case := Array (Option Bool)

/-- What the case says about point `p`. -/
def Case.at (x : Case) (p : Nat) : Option Bool := x[p]?.join

def Fits (x : Case) (S : Nat → Bool) : Prop := ∀ p v, x.at p = some v → S p = v

/-- No point set of the required kind agrees with the case. -/
def No (I : Inst) (cap : Nat) (x : Case) : Prop := ¬ ∃ S, CapSet I cap S ∧ Fits x S

/-- The case that says nothing. -/
def blank (n : Nat) : Case := Array.replicate n none

theorem no_capset_of_no_blank {I : Inst} {cap n : Nat} (h : No I cap (blank n)) : ¬ ∃ S, CapSet I cap S := by
  rintro ⟨S, hS⟩
  refine h ⟨S, hS, ?_⟩
  intro p v hp
  simp only [Case.at, blank, Array.getElem?_replicate] at hp
  split at hp <;> simp at hp

/-! ### Filling in values -/

/-- A point and its next two images under the symmetry; all three are in or all three are out. -/
def orb (I : Inst) (p : Nat) : List Nat := [p, I.perm p, I.perm (I.perm p)]

theorem eq_of_mem_orb {I : Inst} {cap : Nat} {S : Nat → Bool} (hS : CapSet I cap S) {p q : Nat}
    (h : q ∈ orb I p) : S q = S p := by
  simp only [orb, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [hS.1]

def set1 (v : Bool) (x : Case) (p : Nat) : Case := x.setIfInBounds p (some v)

theorem fits_set1 {x : Case} {S : Nat → Bool} {p : Nat} {v : Bool} (hx : Fits x S) (hp : S p = v) :
    Fits (set1 v x p) S := by
  intro q w hq
  simp only [Case.at, set1, Array.getElem?_setIfInBounds] at hq
  split at hq
  · subst_vars
    split at hq <;> simp_all
  · exact hx q w hq

theorem fits_setAll {S : Nat → Bool} {v : Bool} : ∀ (ps : List Nat) {x : Case}, Fits x S → (∀ p ∈ ps, S p = v) →
    Fits (ps.foldl (set1 v) x) S
  | [], _, hx, _ => hx
  | p :: ps, _, hx, h => fits_setAll ps (fits_set1 hx (h p (by simp))) (fun q hq => h q (by simp [hq]))

/-- Record `v` for a point and its images. -/
def put (I : Inst) (x : Case) (p : Nat) (v : Bool) : Case := (orb I p).foldl (set1 v) x

theorem fits_put {I : Inst} {cap : Nat} {S : Nat → Bool} {x : Case} {p : Nat} {v : Bool} (hS : CapSet I cap S)
    (hx : Fits x S) (hp : S p = v) : Fits (put I x p v) S :=
  fits_setAll _ hx fun _ hq => (eq_of_mem_orb hS hq).trans hp

/-- Record "out" for several points and their images. -/
def putOut (I : Inst) (x : Case) (ps : List Nat) : Case := ps.foldl (fun x p => put I x p false) x

theorem fits_putOut {I : Inst} {cap : Nat} {S : Nat → Bool} (hS : CapSet I cap S) : ∀ (ps : List Nat) {x : Case},
    Fits x S → (∀ p ∈ ps, S p = false) → Fits (putOut I x ps) S
  | [], _, hx, _ => hx
  | p :: ps, _, hx, h =>
    fits_putOut hS ps (fits_put hS hx (h p (by simp))) (fun q hq => h q (by simp [hq]))

/-! ### Lines -/

def isIn (x : Case) (p : Nat) : Bool := x.at p == some true
def isFree (x : Case) (p : Nat) : Bool := x.at p == none

theorem count_le {x : Case} {S : Nat → Bool} (hx : Fits x S) : ∀ l : List Nat,
    l.countP (isIn x) + (l.filter (isFree x)).countP S ≤ l.countP S
  | [] => by simp
  | p :: l => by
    have ih := count_le hx l
    rcases h : x.at p with _ | _ | _
    · simp only [List.countP_cons, List.filter_cons, isIn, isFree, h] at *
      simp only [beq_self_eq_true, ite_true, List.countP_cons]
      simp only [reduceCtorEq, beq_iff_eq, ite_false]
      omega
    · simp only [List.countP_cons, List.filter_cons, isIn, isFree, h] at *
      simp
      omega
    · have := hx p true h
      simp only [List.countP_cons, List.filter_cons, isIn, isFree, h, this] at *
      simp
      omega

/-- The case already breaks this line. -/
def bad (cap : Nat) (x : Case) (l : List Nat) : Bool :=
  decide (cap < l.countP (isIn x)) || l.all (fun p => x.at p == some false)

theorem no_of_bad {I : Inst} {cap : Nat} {x : Case} {l : List Nat} (hl : l ∈ I.lines) (h : bad cap x l = true) :
    No I cap x := by
  rintro ⟨S, hS, hx⟩
  have hline := hS.2 l hl
  have hc := count_le hx l
  simp only [bad, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · obtain ⟨p, hp, hSp⟩ := List.countP_pos_iff.mp (show 0 < l.countP S from hline.1)
    have := hx p false (h p hp)
    simp [this] at hSp

theorem no_of_split {I : Inst} {cap : Nat} {x : Case} (p : Nat) (h1 : No I cap (put I x p true))
    (h0 : No I cap (put I x p false)) : No I cap x := by
  rintro ⟨S, hS, hx⟩
  cases hp : S p
  · exact h0 ⟨S, hS, fits_put hS hx hp⟩
  · exact h1 ⟨S, hS, fits_put hS hx hp⟩

theorem no_of_force {I : Inst} {cap : Nat} {x : Case} {l : List Nat} (p : Nat) (v : Bool) (hl : l ∈ I.lines)
    (hb : bad cap (put I x p (!v)) l = true) (h : No I cap (put I x p v)) : No I cap x := by
  cases v
  · exact no_of_split p (no_of_bad hl hb) h
  · exact no_of_split p h (no_of_bad hl hb)

/-! ### Leftover symmetry -/

/-- `h` as a map on points (numbers outside the table stay put). -/
def mp (h : Array Nat) (p : Nat) : Nat := h[p]?.getD p

/-- `h` carries lines to lines and carries each group {p, g p, g (g p)} into such a group. -/
def IsSym (I : Inst) (h : Array Nat) : Prop :=
  (∀ l ∈ I.lines, ∃ m ∈ I.lines, (l.map (mp h)).Perm m) ∧ ∀ p, mp h (I.perm p) ∈ orb I (mp h p)

theorem capset_comp {I : Inst} {cap : Nat} {S : Nat → Bool} {h : Array Nat} (hh : IsSym I h) (hS : CapSet I cap S) :
    CapSet I cap (fun p => S (mp h p)) := by
  refine ⟨fun p => eq_of_mem_orb hS (hh.2 p), fun l hl => ?_⟩
  obtain ⟨m, hm, hp⟩ := hh.1 l hl
  have : l.countP (fun p => S (mp h p)) = m.countP S := by
    rw [← hp.countP_eq S, List.countP_map]; rfl
  rw [this]
  exact hS.2 m hm

/-- Program that tests `IsSym`; `js` suggests, line by line, which line is the image. -/
def symOk (I : Inst) (h : Array Nat) (js : List Nat) : Bool :=
  (js.length == I.lines.length) &&
  (I.lines.zip js).all (fun lj => match I.lines[lj.2]? with
    | some m => (lj.1.map (mp h)).isPerm m
    | none => false) &&
  (List.range (max I.g.length h.size)).all (fun p => (orb I (mp h p)).contains (mp h (I.perm p)))

theorem isSym_of_ok {I : Inst} {h : Array Nat} {js : List Nat} (hk : symOk I h js = true) : IsSym I h := by
  simp only [symOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hk
  obtain ⟨⟨hlen, hl⟩, hg⟩ := hk
  constructor
  · intro l hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hz : (I.lines[i], js[i]'(hlen ▸ hi)) ∈ I.lines.zip js := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip, hlen, hi], by simp⟩
    have := hl _ hz
    split at this
    · next m hm => exact ⟨m, List.mem_of_getElem? hm, List.isPerm_iff.mp this⟩
    · simp at this
  · intro p
    by_cases hp : p < max I.g.length h.size
    · exact hg p hp
    · have h1 : I.g.length ≤ p := by omega
      have h2 : h.size ≤ p := by omega
      have e : I.perm p = p := by simp [Inst.perm, List.getD, List.getElem?_eq_none h1]
      rw [e]
      simp [orb]

/-- `h` respects the case: whatever is recorded for a point is also recorded for its image. -/
def keeps (x : Case) (h : Array Nat) : Bool :=
  (List.range x.size).all fun p => match x.at p with
    | none => true
    | some v => x.at (mp h p) == some v

theorem fits_comp {x : Case} {h : Array Nat} {S : Nat → Bool} (hk : keeps x h = true) (hx : Fits x S) :
    Fits x (fun p => S (mp h p)) := by
  intro p v hp
  have hlt : p < x.size := by
    apply Classical.byContradiction
    intro hge
    simp [Case.at, Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp
  have := List.all_eq_true.mp hk p (List.mem_range.mpr hlt)
  rw [hp] at this
  exact hx _ _ (by simpa using this)

theorem no_of_sym {I : Inst} {cap : Nat} {x : Case} (p : Nat) (hs : List (Array Nat))
    (hsym : ∀ h ∈ hs, IsSym I h) (hkeep : ∀ h ∈ hs, keeps x h = true)
    (h1 : No I cap (put I x p true)) (h0 : No I cap (putOut I x (hs.map (mp · p)))) : No I cap x := by
  rintro ⟨S, hS, hx⟩
  by_cases hex : ∃ h ∈ hs, S (mp h p) = true
  · obtain ⟨h, hh, hp⟩ := hex
    have hS' := capset_comp (hsym h hh) hS
    exact h1 ⟨_, hS', fits_put hS' (fits_comp (hkeep h hh) hx) hp⟩
  · refine h0 ⟨S, hS, fits_putOut hS _ hx ?_⟩
    intro q hq
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hq
    cases hv : S (mp h p)
    · rfl
    · exact absurd ⟨h, hh, hv⟩ hex

/-! ### The formula for a case -/

/-- One name for each group {p, g p, g (g p)}. -/
def rep (I : Inst) (p : Nat) : Nat := min p (min (I.perm p) (I.perm (I.perm p)))

theorem rep_mem (I : Inst) (p : Nat) : rep I p ∈ orb I p := by
  simp only [rep, orb, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- What is left of one line's rule once the recorded points are taken out. -/
def caseLine (I : Inst) (cap : Nat) (x : Case) (l : List Nat) : List (List (Literal Nat)) :=
  let free := (l.filter (isFree x)).map (rep I)
  let c := l.countP (isIn x)
  (if c = 0 then [free.map (·, true)] else []) ++ (subsLen (cap + 1 - c) free).map (·.map (·, false))

def caseCNF (I : Inst) (cap : Nat) (reps : List Nat) (x : Case) : CNF Nat :=
  ofClauses ((pick I reps).flatMap (caseLine I cap x))

theorem sat_caseCNF {I : Inst} {cap : Nat} {S : Nat → Bool} {x : Case} (reps : List Nat) (hS : CapSet I cap S)
    (hx : Fits x S) : (caseCNF I cap reps x).Sat S := by
  apply sat_foldl S _ _ CNF.sat_empty
  intro c hc
  obtain ⟨l, hl, hc⟩ := List.mem_flatMap.mp hc
  have hline := hS.2 l (mem_lines_of_mem_pick hl)
  have hrep : ∀ p, S (rep I p) = S p := fun p => eq_of_mem_orb hS (rep_mem I p)
  have hcount := count_le hx l
  simp only [caseLine, List.mem_append, List.mem_map] at hc
  rcases hc with hc | ⟨s, hs, rfl⟩
  · split at hc
    · next h0 =>
      simp only [List.mem_singleton] at hc
      subst hc
      obtain ⟨p, hp, hSp⟩ := List.countP_pos_iff.mp (show 0 < l.countP S from hline.1)
      have hf : isFree x p = true := by
        rcases hv : x.at p with _ | _ | _
        · simp [isFree, hv]
        · simp [hx p false hv] at hSp
        · have := List.countP_eq_zero.mp h0 p hp
          simp [isIn, hv] at this
      refine ⟨(rep I p, true), ?_, by simp [hrep, hSp]⟩
      simp only [List.mem_map, List.mem_filter]
      exact ⟨rep I p, ⟨p, ⟨hp, hf⟩, rfl⟩, rfl⟩
    · simp at hc
  · obtain ⟨hsub, hlen⟩ := subsLen_spec _ _ _ hs
    have hle : s.countP S ≤ ((l.filter (isFree x)).map (rep I)).countP S := hsub.countP_le
    have he : ((l.filter (isFree x)).map (rep I)).countP S = (l.filter (isFree x)).countP S := by
      rw [List.countP_map]
      exact List.countP_congr fun p _ => by simp [hrep]
    have hne : s.countP S ≠ s.length := by omega
    have : ¬ ∀ y ∈ s, S y = true := fun hall => hne (List.countP_eq_length.mpr hall)
    obtain ⟨y, hy⟩ := Classical.not_forall.mp this
    obtain ⟨hys, hSy⟩ := Classical.not_imp.mp hy
    exact ⟨(y, false), List.mem_map.mpr ⟨y, hys, rfl⟩, by simpa using hSy⟩

theorem no_of_leaf {I : Inst} {cap : Nat} {x : Case} (reps : List Nat) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof (caseCNF I cap reps x) = true) : No I cap x := by
  rintro ⟨S, hS, hx⟩
  have hsat := sat_caseCNF reps hS hx
  have := LRAT.check_sound proof _ h S
  simp [CNF.Sat] at hsat
  simp [hsat] at this

end Erdos1159

#print axioms Erdos1159.no_of_leaf
#print axioms Erdos1159.no_of_sym
#print axioms Erdos1159.no_capset_of_no_blank
