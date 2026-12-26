import LeanMathLab.Erdos1159.Plane

/-!
# Erdos #1159: the list of symmetry types is complete

`Encode.lean` and `Cases.lean` prove "no cap set is carried to itself by this one symmetry". This file proves the
step from a list of such symmetries to *every* symmetry of the plane of order 3 or more.

* `Col L h`       `h` is a symmetry (collineation) of the plane with line table `L`
* `NoCol L x`     no symmetry agrees with the partial map `x`; the rules that can produce it are below
* `Complete L R`  every symmetry `h` either has `h (h p) = p` for all points, or some power of `h` is a
                  conjugate of a symmetry in the list `R`
* `no_capset_of_complete`  if `Complete L R` and no cap set is carried to itself by any member of `R`,
                  then no cap set is carried to itself by any symmetry of order 3 or more
-/

namespace Erdos1159

abbrev Tab := Array (List Nat)

/-- Line number `i`; empty if there is no such line. -/
def ln (L : Tab) (i : Nat) : List Nat := L.getD i []

theorem ln_lt {L : Tab} {i p : Nat} (h : p ∈ ln L i) : i < L.size := by
  unfold ln at h
  by_cases hi : i < L.size
  · exact hi
  · simp [hi] at h

theorem ln_eq {L : Tab} {i : Nat} (hi : i < L.size) : ln L i = L.toList[i]'(by simpa using hi) := by
  simp [ln, hi]

theorem ln_eq' {L : Tab} {i : Nat} (hi : i < L.size) : L.toList[i]'(by simpa using hi) = ln L i := (ln_eq hi).symm

/-- What is used of "projective plane": points are numbered below the number of lines, a line lists no point
twice, all lines have the same length, and two different points lie together on at most one line
(equivalently: two different lines share at most one point). -/
structure Pl (L : Tab) : Prop where
  pts : ∀ i p, p ∈ ln L i → p < L.size
  nodup : ∀ i, (ln L i).Nodup
  len : ∀ i j, i < L.size → j < L.size → (ln L i).length = (ln L j).length
  two : ∀ i j a b, a ∈ ln L i → b ∈ ln L i → a ∈ ln L j → b ∈ ln L j → a ≠ b → i = j

theorem lmo_get : ∀ (ls : List (List Nat)), LinesMeetOnce ls → ∀ i j (hi : i < ls.length) (hj : j < ls.length),
    i < j → (ls[i]).countP (fun p => decide (p ∈ ls[j])) = 1
  | [], _, i, _, hi, _, _ => by simp at hi
  | l :: rest, h, i, j, hi, hj, hij => by
    unfold LinesMeetOnce at h
    match i, j with
    | _, 0 => omega
    | 0, j + 1 =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact h.1 _ (List.getElem_mem _)
    | i + 1, j + 1 =>
      simp only [List.getElem_cons_succ]
      exact lmo_get rest h.2 i j _ _ (by omega)

theorem two_of_countP {l : List Nat} {p : Nat → Bool} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (pa : p a = true) (pb : p b = true) : l.countP p ≠ 1 := by
  intro h
  rw [List.countP_eq_length_filter] at h
  have ha' : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, pa⟩
  have hb' : b ∈ l.filter p := List.mem_filter.mpr ⟨hb, pb⟩
  match hf : l.filter p, h with
  | [x], _ =>
    rw [hf] at ha' hb'
    simp at ha' hb'
    exact hab (ha'.trans hb'.symm)

theorem Pl.of_isPlane {L : Tab} {g : List Nat} {q : Nat} (h : IsPlane ⟨L.toList, g⟩ q) : Pl L := by
  obtain ⟨_, hn, hl, _, hm⟩ := h
  have hmem : ∀ i, i < L.size → ln L i ∈ L.toList := fun i hi => by rw [ln_eq hi]; exact List.getElem_mem _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i p hp
    have := (hl _ (hmem i (ln_lt hp))).2.2 p hp
    simpa using this
  · intro i
    by_cases hi : i < L.size
    · exact (hl _ (hmem i hi)).2.1
    · simp [ln, hi]
  · intro i j hi hj
    rw [(hl _ (hmem i hi)).1, (hl _ (hmem j hj)).1]
  · intro i j a b hai hbi haj hbj hab
    have hi := ln_lt hai
    have hj := ln_lt haj
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · have := lmo_get _ hm i j (by simpa using hi) (by simpa using hj) hij
      rw [ln_eq' hi, ln_eq' hj] at this
      exact absurd this (two_of_countP hai hbi hab (by simpa using haj) (by simpa using hbj))
    · exact hij
    · have := lmo_get _ hm j i (by simpa using hj) (by simpa using hi) hij
      rw [ln_eq' hi, ln_eq' hj] at this
      exact absurd this (two_of_countP haj hbj hab (by simpa using hai) (by simpa using hbi))

/-- `h` is a symmetry of the plane: it moves the points among themselves one-to-one, and the image of every line
lies inside a line. -/
structure Col (L : Tab) (h : Nat → Nat) : Prop where
  lt : ∀ p, p < L.size → h p < L.size
  inj : ∀ p q, p < L.size → q < L.size → h p = h q → p = q
  line : ∀ i, i < L.size → ∃ j, j < L.size ∧ ∀ p ∈ ln L i, h p ∈ ln L j

theorem Col.comp {L : Tab} {g h : Nat → Nat} (hg : Col L g) (hh : Col L h) : Col L (fun p => g (h p)) := by
  refine ⟨fun p hp => hg.lt _ (hh.lt p hp), ?_, ?_⟩
  · intro p q hp hq e
    exact hh.inj p q hp hq (hg.inj _ _ (hh.lt p hp) (hh.lt q hq) e)
  · intro i hi
    obtain ⟨j, hj, h1⟩ := hh.line i hi
    obtain ⟨k, hk, h2⟩ := hg.line j hj
    exact ⟨k, hk, fun p hp => h2 _ (h1 p hp)⟩

/-- A list without repeats that sits inside a list that is no longer is a rearrangement of it. -/
theorem perm_of_nodup_subset : ∀ (l1 l2 : List Nat), l1.Nodup → l1 ⊆ l2 → l2.length ≤ l1.length → l1.Perm l2
  | [], l2, _, _, h => by
    have : l2 = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this
    exact .nil
  | a :: t, l2, hnd, hs, hl => by
    have ha : a ∈ l2 := hs (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have ht : t ⊆ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = a) => hnd'.1 (e ▸ hx))).mpr (hs (List.mem_cons_of_mem _ hx))
    have hlen : (l2.erase a).length ≤ t.length := by
      rw [List.length_erase_of_mem ha]
      simp at hl
      omega
    exact ((perm_of_nodup_subset t _ hnd'.2 ht hlen).cons a).trans (List.perm_cons_erase ha).symm

/-- The image of a line is a whole line. -/
theorem Col.image {L : Tab} (hP : Pl L) {h : Nat → Nat} (hc : Col L h) {i : Nat} (hi : i < L.size) :
    ∃ j, j < L.size ∧ ((ln L i).map h).Perm (ln L j) := by
  obtain ⟨j, hj, hsub⟩ := hc.line i hi
  refine ⟨j, hj, ?_⟩
  have hnd : ((ln L i).map h).Nodup := by
    refine List.pairwise_map.mpr ((hP.nodup i).imp_of_mem ?_)
    intro x y hx hy hne e
    exact hne (hc.inj x y (hP.pts i x hx) (hP.pts i y hy) e)
  have hss : (ln L i).map h ⊆ ln L j := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hsub x hx
  exact perm_of_nodup_subset _ _ hnd hss (by rw [List.length_map, hP.len i j hi hj]; exact Nat.le_refl _)

/-- Three points on a line go to three points on a line. -/
theorem Col.keeps_in {L : Tab} (hP : Pl L) {h : Nat → Nat} (hc : Col L h) {i j a b c : Nat}
    (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hx : c ∈ ln L i) (hab : a ≠ b)
    (ha' : h a ∈ ln L j) (hb' : h b ∈ ln L j) : h c ∈ ln L j := by
  obtain ⟨k, _, hk⟩ := hc.line i (ln_lt ha)
  have hne : h a ≠ h b := fun e => hab (hc.inj a b (hP.pts i a ha) (hP.pts i b hb) e)
  have : k = j := hP.two k j _ _ (hk a ha) (hk b hb) ha' hb' hne
  exact this ▸ hk c hx

/-- A point off the line through `a` and `b` goes to a point off the line through their images. -/
theorem Col.keeps_out {L : Tab} (hP : Pl L) {h : Nat → Nat} (hc : Col L h) {i j a b c : Nat}
    (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hcn : c < L.size) (hx : c ∉ ln L i) (hab : a ≠ b)
    (ha' : h a ∈ ln L j) (hb' : h b ∈ ln L j) : h c ∉ ln L j := by
  intro hcj
  obtain ⟨k, _, hk⟩ := hc.image hP (ln_lt ha)
  have hne : h a ≠ h b := fun e => hab (hc.inj a b (hP.pts i a ha) (hP.pts i b hb) e)
  have hka : h a ∈ ln L k := hk.subset (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hkb : h b ∈ ln L k := hk.subset (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have e : k = j := hP.two k j _ _ hka hkb ha' hb' hne
  subst e
  obtain ⟨z, hz, hzc⟩ := List.mem_map.mp (hk.symm.subset hcj)
  have : z = c := hc.inj z c (hP.pts i z hz) hcn hzc
  exact hx (this ▸ hz)

/-- The point where two lines cross goes to the point where their images cross. -/
theorem Col.meet {L : Tab} (hP : Pl L) {h : Nat → Nat} (hc : Col L h) {i k i' k' a b c d x x' : Nat}
    (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hxi : x ∈ ln L i) (hab : a ≠ b)
    (hcc : c ∈ ln L k) (hd : d ∈ ln L k) (hxk : x ∈ ln L k) (hcd : c ≠ d)
    (ha' : h a ∈ ln L i') (hb' : h b ∈ ln L i') (hc' : h c ∈ ln L k') (hd' : h d ∈ ln L k')
    (hne : i' ≠ k') (h1 : x' ∈ ln L i') (h2 : x' ∈ ln L k') : h x = x' := by
  have e1 := hc.keeps_in hP ha hb hxi hab ha' hb'
  have e2 := hc.keeps_in hP hcc hd hxk hcd hc' hd'
  refine Classical.byContradiction fun hn => hne (hP.two i' k' _ _ e1 h1 e2 h2 hn)


/-! ### Partial maps and "no symmetry agrees with this partial map" -/

/-- What the partial map `x` says about point `p`. A value of `n` or more means "nothing". -/
def val (n : Nat) (x : Array Nat) (p : Nat) : Nat := x.getD p n

def Agrees (n : Nat) (x : Array Nat) (h : Nat → Nat) : Prop := ∀ p, val n x p < n → h p = val n x p

/-- No symmetry of the plane agrees with the partial map `x`. -/
def NoCol (L : Tab) (x : Array Nat) : Prop := ¬ ∃ h, Col L h ∧ Agrees L.size x h

theorem val_set_self {n : Nat} {x : Array Nat} {p v : Nat} (hp : p < x.size) :
    val n (x.setIfInBounds p v) p = v := by
  simp [val, hp]

theorem val_set_ne {n : Nat} {x : Array Nat} {p q v : Nat} (h : q ≠ p) :
    val n (x.setIfInBounds p v) q = val n x q := by
  simp [val, Ne.symm h]

theorem val_size {n : Nat} {x : Array Nat} {p : Nat} (h : val n x p < n) : p < x.size := by
  by_cases hp : p < x.size
  · exact hp
  · simp [val, hp] at h

theorem agrees_set {n : Nat} {x : Array Nat} {h : Nat → Nat} {p v : Nat} (hf : Agrees n x h) (hv : h p = v) :
    Agrees n (x.setIfInBounds p v) h := by
  intro q hq
  by_cases e : q = p
  · subst e
    rw [val_set_self (by simpa using val_size hq)]
    exact hv
  · rw [val_set_ne e] at hq ⊢
    exact hf q hq

/-- Outcome of one deduction from the partial map `x`: a contradiction, or a partial map that every
symmetry agreeing with `x` also agrees with. -/
inductive Res (L : Tab) (x : Array Nat) : Type
  | bad (pf : NoCol L x)
  | next (y : Array Nat) (pf : ∀ h, Col L h → Agrees L.size x h → Agrees L.size y h)

theorem stepD_eq {L : Tab} (hP : Pl L) {x : Array Nat} {h : Nat → Nat} (hc : Col L h) (hf : Agrees L.size x h)
    {xq a b c d i k i' k' x' : Nat}
    (hs : a ≠ b ∧ c ≠ d ∧ a ∈ ln L i ∧ b ∈ ln L i ∧ xq ∈ ln L i ∧ c ∈ ln L k ∧ d ∈ ln L k ∧ xq ∈ ln L k ∧
      val L.size x a < L.size ∧ val L.size x b < L.size ∧ val L.size x c < L.size ∧ val L.size x d < L.size)
    (hi : val L.size x a ∈ ln L i' ∧ val L.size x b ∈ ln L i' ∧ val L.size x c ∈ ln L k' ∧ val L.size x d ∈ ln L k')
    (hik : i' ≠ k') (hx : x' ∈ ln L i' ∧ x' ∈ ln L k') : h xq = x' := by
  obtain ⟨hab, hcd, ha, hb, hxi, hcc, hd, hxk, va, vb, vc, vd⟩ := hs
  obtain ⟨ia, ib, kc, kd⟩ := hi
  rw [← hf a va] at ia; rw [← hf b vb] at ib; rw [← hf c vc] at kc; rw [← hf d vd] at kd
  exact hc.meet hP ha hb hxi hab hcc hd hxk hcd ia ib kc kd hik hx.1 hx.2

theorem fit_out {L : Tab} (hP : Pl L) {x : Array Nat} {h : Nat → Nat} (hc : Col L h) (hf : Agrees L.size x h)
    {a b c i k j : Nat} (hab : a ≠ b) (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hck : c ∈ ln L k) (hci : c ∉ ln L i)
    (va : val L.size x a < L.size) (vb : val L.size x b < L.size) (vc : val L.size x c < L.size)
    (ja : val L.size x a ∈ ln L j) (jb : val L.size x b ∈ ln L j) (jc : val L.size x c ∈ ln L j) : False := by
  rw [← hf a va] at ja; rw [← hf b vb] at jb; rw [← hf c vc] at jc
  exact hc.keeps_out hP ha hb (hP.pts k c hck) hci hab ja jb jc

theorem fit_inj {L : Tab} {x : Array Nat} {h : Nat → Nat} (hc : Col L h) (hf : Agrees L.size x h)
    {xq y x' : Nat} (e : h xq = x') (hy : y ≠ xq) (hyn : y < L.size) (hxq : xq < L.size) (hx' : x' < L.size)
    (hv : val L.size x y = x') : False := by
  have e2 := hf y (by rw [hv]; exact hx')
  rw [hv, ← e] at e2
  exact hy (hc.inj _ _ hyn hxq e2)

/-- Deduce the image of `xq`, the crossing point of the line through `a, b` (line `i`) and the line through
`c, d` (line `k`), whose images are already known. `J`, `M` and `inv` are lookup tables that are not trusted:
whatever they return is tested against the line table. -/
def stepD (L : Tab) (hP : Pl L) (J M inv x : Array Nat) (xq a b c d i k : Nat) : Option (Res L x) :=
  if hs : a ≠ b ∧ c ≠ d ∧ a ∈ ln L i ∧ b ∈ ln L i ∧ xq ∈ ln L i ∧ c ∈ ln L k ∧ d ∈ ln L k ∧ xq ∈ ln L k ∧
      val L.size x a < L.size ∧ val L.size x b < L.size ∧ val L.size x c < L.size ∧ val L.size x d < L.size then
    if hi : val L.size x a ∈ ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) ∧
        val L.size x b ∈ ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) ∧
        val L.size x c ∈ ln L (J.getD (val L.size x c * L.size + val L.size x d) 0) ∧
        val L.size x d ∈ ln L (J.getD (val L.size x c * L.size + val L.size x d) 0) then
      if hik : J.getD (val L.size x a * L.size + val L.size x b) 0 = J.getD (val L.size x c * L.size + val L.size x d) 0 then
        if hc : c ∉ ln L i then
          some (.bad (by
            rintro ⟨h, hcol, hf⟩
            obtain ⟨hab, _, ha, hb, _, hcc, _, _, va, vb, vc, _⟩ := hs
            exact fit_out hP hcol hf hab ha hb hcc hc va vb vc hi.1 hi.2.1 (hik ▸ hi.2.2.1)))
        else if hd : d ∉ ln L i then
          some (.bad (by
            rintro ⟨h, hcol, hf⟩
            obtain ⟨hab, _, ha, hb, _, _, hdd, _, va, vb, _, vd⟩ := hs
            exact fit_out hP hcol hf hab ha hb hdd hd va vb vd hi.1 hi.2.1 (hik ▸ hi.2.2.2)))
        else none
      else
        if hx : M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
              J.getD (val L.size x c * L.size + val L.size x d) 0) 0 ∈
                ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) ∧
            M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
              J.getD (val L.size x c * L.size + val L.size x d) 0) 0 ∈
                ln L (J.getD (val L.size x c * L.size + val L.size x d) 0) then
          if hy : inv.getD (M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0) L.size ≠ xq ∧
              inv.getD (M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0) L.size < L.size ∧
              val L.size x (inv.getD (M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0) L.size) =
                M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0 then
            some (.bad (by
              rintro ⟨h, hcol, hf⟩
              have e := stepD_eq hP hcol hf hs hi hik hx
              exact fit_inj hcol hf e hy.1 hy.2.1 (hP.pts _ _ hs.2.2.2.2.1) (hP.pts _ _ hx.1) hy.2.2))
          else if hq : val L.size x xq < L.size ∧ val L.size x xq ≠
              M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0 then
            some (.bad (by
              rintro ⟨h, hcol, hf⟩
              have e := stepD_eq hP hcol hf hs hi hik hx
              exact hq.2 ((hf xq hq.1).symm.trans e)))
          else
            some (.next (x.setIfInBounds xq (M.getD (J.getD (val L.size x a * L.size + val L.size x b) 0 * L.size +
                J.getD (val L.size x c * L.size + val L.size x d) 0) 0))
              (fun _ hcol hf => agrees_set hf (stepD_eq hP hcol hf hs hi hik hx)))
        else none
    else none
  else none

theorem fit_in {L : Tab} (hP : Pl L) {x : Array Nat} {h : Nat → Nat} (hc : Col L h) (hf : Agrees L.size x h)
    {a b c i j : Nat} (hab : a ≠ b) (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hci : c ∈ ln L i)
    (va : val L.size x a < L.size) (vb : val L.size x b < L.size) (vc : val L.size x c < L.size)
    (ja : val L.size x a ∈ ln L j) (jb : val L.size x b ∈ ln L j) : val L.size x c ∈ ln L j := by
  rw [← hf a va] at ja; rw [← hf b vb] at jb; rw [← hf c vc]
  exact hc.keeps_in hP ha hb hci hab ja jb

/-- Test that `c`, on the line through `a` and `b` (line `i`), has its image on the line through their images. -/
def stepK (L : Tab) (hP : Pl L) (J x : Array Nat) (a b c i : Nat) : Option (Res L x) :=
  if hs : a ≠ b ∧ a ∈ ln L i ∧ b ∈ ln L i ∧ c ∈ ln L i ∧
      val L.size x a < L.size ∧ val L.size x b < L.size ∧ val L.size x c < L.size then
    if hi : val L.size x a ∈ ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) ∧
        val L.size x b ∈ ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) then
      if hc : val L.size x c ∉ ln L (J.getD (val L.size x a * L.size + val L.size x b) 0) then
        some (.bad (by
          rintro ⟨h, hcol, hf⟩
          obtain ⟨hab, ha, hb, hcc, va, vb, vc⟩ := hs
          exact hc (fit_in hP hcol hf hab ha hb hcc va vb vc hi.1 hi.2)))
      else some (.next x fun _ _ hf => hf)
    else none
  else none

inductive Step
  | D (xq a b c d i k : Nat)
  | K (a b c i : Nat)

/-- Run a list of deductions. `none` means a step could not be carried out. -/
def run (L : Tab) (hP : Pl L) (J M : Array Nat) : List Step → (inv x : Array Nat) → Option (Res L x)
  | [], _, x => some (.next x fun _ _ hf => hf)
  | .K a b c i :: rest, inv, x =>
    match stepK L hP J x a b c i with
    | none => none
    | some (.bad pf) => some (.bad pf)
    | some (.next y pf) =>
      match run L hP J M rest inv y with
      | none => none
      | some (.bad pf') => some (.bad fun ⟨h, hc, hf⟩ => pf' ⟨h, hc, pf h hc hf⟩)
      | some (.next z pf') => some (.next z fun h hc hf => pf' h hc (pf h hc hf))
  | .D xq a b c d i k :: rest, inv, x =>
    match stepD L hP J M inv x xq a b c d i k with
    | none => none
    | some (.bad pf) => some (.bad pf)
    | some (.next y pf) =>
      match run L hP J M rest (inv.setIfInBounds (val L.size y xq) xq) y with
      | none => none
      | some (.bad pf') => some (.bad fun ⟨h, hc, hf⟩ => pf' ⟨h, hc, pf h hc hf⟩)
      | some (.next z pf') => some (.next z fun h hc hf => pf' h hc (pf h hc hf))

/-! ### Rules for splitting on the image of a point -/

theorem noCol_of_all {L : Tab} {x : Array Nat} {p : Nat} (hp : p < L.size)
    (H : ∀ v, v < L.size → NoCol L (x.setIfInBounds p v)) : NoCol L x :=
  fun ⟨h, hc, hf⟩ => H (h p) (hc.lt p hp) ⟨h, hc, agrees_set hf rfl⟩

/-- `v` is already the image of another point `y`. -/
theorem noCol_inj {L : Tab} {x : Array Nat} {p v y : Nat} (hp : p < x.size) (hpn : p < L.size) (hy : y ≠ p)
    (hyn : y < L.size) (hv : v < L.size) (hyv : val L.size x y = v) : NoCol L (x.setIfInBounds p v) := by
  rintro ⟨h, hc, hf⟩
  have e1 := hf p (by rw [val_set_self hp]; exact hv)
  have e2 := hf y (by rw [val_set_ne hy, hyv]; exact hv)
  rw [val_set_self hp] at e1
  rw [val_set_ne hy, hyv] at e2
  exact hy (hc.inj y p hyn hpn (e2.trans e1.symm))

/-- `p` is off the line through `a` and `b`, but `v` is on the line through their images. -/
theorem noCol_line {L : Tab} (hP : Pl L) {x : Array Nat} {p v a b i j : Nat} (hp : p < x.size) (hpn : p < L.size)
    (hab : a ≠ b) (ha : a ∈ ln L i) (hb : b ∈ ln L i) (hpi : p ∉ ln L i)
    (va : val L.size x a < L.size) (vb : val L.size x b < L.size)
    (ja : val L.size x a ∈ ln L j) (jb : val L.size x b ∈ ln L j) (hv : v ∈ ln L j) :
    NoCol L (x.setIfInBounds p v) := by
  rintro ⟨h, hc, hf⟩
  have hap : a ≠ p := fun e => hpi (e ▸ ha)
  have hbp : b ≠ p := fun e => hpi (e ▸ hb)
  have e1 := hf p (by rw [val_set_self hp]; exact hP.pts j v hv)
  have ea := hf a (by rw [val_set_ne hap]; exact va)
  have eb := hf b (by rw [val_set_ne hbp]; exact vb)
  rw [val_set_self hp] at e1
  rw [val_set_ne hap] at ea
  rw [val_set_ne hbp] at eb
  rw [← ea] at ja; rw [← eb] at jb; rw [← e1] at hv
  exact hc.keeps_out hP ha hb hpn hpi hab ja jb hv

/-- A symmetry `g` carries the partial map `y` onto `y0`, and `y0` is impossible: then so is `y`. -/
theorem noCol_sym {L : Tab} {g : Nat → Nat} (hg : Col L g) {y y0 : Array Nat}
    (hm : ∀ q, q < y0.size → val L.size y0 q < L.size → val L.size y q < L.size ∧ g (val L.size y q) = val L.size y0 q)
    (H : NoCol L y0) : NoCol L y := by
  rintro ⟨h, hc, hf⟩
  refine H ⟨fun p => g (h p), hg.comp hc, ?_⟩
  intro q hq
  obtain ⟨h1, h2⟩ := hm q (val_size hq) hq
  show g (h q) = _
  rw [hf q h1, h2]

/-! ### The chain of base points -/

/-- A permutation stored as an array, read as a map on points. -/
def ap (a : Array Nat) (p : Nat) : Nat := a.getD p p

/-- First `b`, then `a`. -/
def cmp (a b : Array Nat) : Array Nat := b.map (ap a)

theorem ap_cmp {a b : Array Nat} {p : Nat} (hp : p < b.size) : ap (cmp a b) p = ap a (ap b p) := by
  simp [ap, cmp, hp]

theorem size_cmp {a b : Array Nat} : (cmp a b).size = b.size := by simp [cmp]

/-- The partial map that keeps every point of `bs` where it is and says nothing else. -/
def fixCase (n : Nat) (bs : List Nat) : Array Nat := bs.foldl (fun x b => x.setIfInBounds b b) (Array.replicate n n)

theorem agrees_foldl {n : Nat} {h : Nat → Nat} : ∀ (bs : List Nat) (x : Array Nat), Agrees n x h → (∀ b ∈ bs, h b = b) →
    Agrees n (bs.foldl (fun x b => x.setIfInBounds b b) x) h
  | [], _, hf, _ => hf
  | b :: bs, x, hf, hb => by
    simp only [List.foldl_cons]
    exact agrees_foldl bs _ (agrees_set hf (hb b (by simp))) (fun c hc => hb c (by simp [hc]))

theorem agrees_fixCase {n : Nat} {h : Nat → Nat} {bs : List Nat} (hb : ∀ b ∈ bs, h b = b) : Agrees n (fixCase n bs) h := by
  refine agrees_foldl bs _ ?_ hb
  intro p hp
  exfalso
  by_cases hpn : p < n <;> simp [val, hpn] at hp

/-- Every symmetry that fixes the points of `bs` sends `b` to a point that some member of `us` sends back to `b`. -/
def LevelOK (L : Tab) (bs : List Nat) (b : Nat) (us : List (Array Nat)) : Prop :=
  ∀ h, Col L h → (∀ a ∈ bs, h a = a) → ∃ u ∈ us, ap u (h b) = b

theorem levelOK_of {L : Tab} {bs : List Nat} {b : Nat} {us : List (Array Nat)} (hb : b < L.size)
    (H : ∀ v, v < L.size → (∃ u ∈ us, ap u v = b) ∨ NoCol L ((fixCase L.size bs).setIfInBounds b v)) :
    LevelOK L bs b us := by
  intro h hc hfix
  rcases H (h b) (hc.lt b hb) with hu | hn
  · exact hu
  · exact absurd ⟨h, hc, agrees_set (agrees_fixCase hfix) rfl⟩ hn

/-- The whole certificate for "these are all the symmetries": four base points; at each stage the helpers in `U`
undo every possible image of the next base point; and a symmetry fixing all four base points fixes everything. -/
structure Chain (L : Tab) (b1 b2 b3 b4 : Nat) (U1 U2 U3 U4 : List (Array Nat)) : Prop where
  l1 : LevelOK L [] b1 U1
  l2 : LevelOK L [b1] b2 U2
  l3 : LevelOK L [b1, b2] b3 U3
  l4 : LevelOK L [b1, b2, b3] b4 U4
  rigid : ∀ h, Col L h → (∀ a ∈ [b1, b2, b3, b4], h a = a) → ∀ p, p < L.size → h p = p
  c1 : ∀ u ∈ U1, Col L (ap u)
  c2 : ∀ u ∈ U2, Col L (ap u) ∧ ap u b1 = b1
  c3 : ∀ u ∈ U3, Col L (ap u) ∧ ap u b1 = b1 ∧ ap u b2 = b2
  c4 : ∀ u ∈ U4, Col L (ap u) ∧ ap u b1 = b1 ∧ ap u b2 = b2 ∧ ap u b3 = b3

/-- Every symmetry is undone by a product of one helper from each stage. -/
theorem Chain.factor {L : Tab} {b1 b2 b3 b4 : Nat} {U1 U2 U3 U4 : List (Array Nat)} (C : Chain L b1 b2 b3 b4 U1 U2 U3 U4)
    {h : Nat → Nat} (hc : Col L h) : ∃ u1 ∈ U1, ∃ u2 ∈ U2, ∃ u3 ∈ U3, ∃ u4 ∈ U4,
      ∀ p, p < L.size → ap u4 (ap u3 (ap u2 (ap u1 (h p)))) = p := by
  obtain ⟨u1, m1, e1⟩ := C.l1 h hc (by simp)
  have k1 : Col L (fun p => ap u1 (h p)) := (C.c1 u1 m1).comp hc
  obtain ⟨u2, m2, e2⟩ := C.l2 _ k1 (by simpa using e1)
  obtain ⟨q2, f21⟩ := C.c2 u2 m2
  have k2 : Col L (fun p => ap u2 (ap u1 (h p))) := q2.comp k1
  obtain ⟨u3, m3, e3⟩ := C.l3 _ k2 (by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl
    · show ap u2 (ap u1 (h a)) = a
      rw [e1, f21]
    · exact e2)
  obtain ⟨q3, f31, f32⟩ := C.c3 u3 m3
  have k3 : Col L (fun p => ap u3 (ap u2 (ap u1 (h p)))) := q3.comp k2
  have g1 : ap u3 (ap u2 (ap u1 (h b1))) = b1 := by rw [e1, f21, f31]
  have g2 : ap u3 (ap u2 (ap u1 (h b2))) = b2 := by
    have : ap u2 (ap u1 (h b2)) = b2 := e2
    rw [this, f32]
  obtain ⟨u4, m4, e4⟩ := C.l4 _ k3 (by
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl
    · exact g1
    · exact g2
    · exact e3)
  obtain ⟨q4, f41, f42, f43⟩ := C.c4 u4 m4
  refine ⟨u1, m1, u2, m2, u3, m3, u4, m4, ?_⟩
  refine C.rigid _ (q4.comp k3) ?_
  intro a ha
  simp at ha
  rcases ha with rfl | rfl | rfl | rfl
  · show ap u4 (ap u3 (ap u2 (ap u1 (h a)))) = a
    rw [g1, f41]
  · show ap u4 (ap u3 (ap u2 (ap u1 (h a)))) = a
    rw [g2, f42]
  · show ap u4 (ap u3 (ap u2 (ap u1 (h a)))) = a
    have : ap u3 (ap u2 (ap u1 (h a))) = a := e3
    rw [this, f43]
  · exact e4

/-! ### Every symmetry has a power that is a conjugate of a listed one -/

/-- `f` applied `e` times. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | e + 1, a => iter f e (f a)

/-- `h` has order 1 or 2, or some power of `h` is `c r c⁻¹` for a symmetry `c` and a listed `r`. -/
def Tame (L : Tab) (R : List (Array Nat)) (h : Nat → Nat) : Prop :=
  (∀ p, p < L.size → h (h p) = p) ∨
  ∃ r ∈ R, r.size = L.size ∧ ∃ c, Col L c ∧ ∃ e, ∀ p, p < L.size → iter h e (c p) = c (ap r p)

/-- Every symmetry of the plane is tame. -/
def Complete (L : Tab) (R : List (Array Nat)) : Prop := ∀ h, Col L h → Tame L R h

/-- The same statement for the inverse `w` of `h`, in the form the checker tests it. -/
def TameA (L : Tab) (R : List (Array Nat)) (w : Array Nat) : Prop :=
  (∀ p, p < L.size → ap w (ap w p) = p) ∨
  ∃ r ∈ R, r.size = L.size ∧ ∃ c, Col L c ∧ ∃ e, ∀ p, p < L.size →
    ap r p < L.size ∧ iter (ap w) e (c (ap r p)) = c p

theorem iter_comm {f : Nat → Nat} : ∀ (e a : Nat), iter f e (f a) = f (iter f e a)
  | 0, _ => rfl
  | e + 1, a => by
    show iter f e (f (f a)) = f (iter f e (f a))
    rw [iter_comm e (f a)]

theorem iter_lt {n : Nat} {f : Nat → Nat} (hf : ∀ p, p < n → f p < n) : ∀ (e a : Nat), a < n → iter f e a < n
  | 0, _, h => h
  | e + 1, a, h => iter_lt hf e (f a) (hf a h)

theorem tame_of_inverse {L : Tab} {R : List (Array Nat)} {h : Nat → Nat} {w : Array Nat} (hh : Col L h)
    (hw : Col L (ap w)) (hinv : ∀ p, p < L.size → ap w (h p) = p) (T : TameA L R w) : Tame L R h := by
  have hback : ∀ q, q < L.size → h (ap w q) = q := by
    intro q hq
    have := hinv (ap w q) (hw.lt q hq)
    exact hw.inj _ _ (hh.lt _ (hw.lt q hq)) hq this
  rcases T with A | ⟨r, hr, hsz, c, hc, e, B⟩
  · left
    intro p hp
    have h1 := hinv (h p) (hh.lt p hp)
    have h2 := A (h (h p)) (hh.lt _ (hh.lt p hp))
    rw [h1, hinv p hp] at h2
    exact h2.symm
  · right
    refine ⟨r, hr, hsz, c, hc, e, ?_⟩
    have key : ∀ (e q : Nat), q < L.size → iter h e (iter (ap w) e q) = q := by
      intro e
      induction e with
      | zero => intro q _; rfl
      | succ e ih =>
        intro q hq
        show iter h e (h (iter (ap w) e (ap w q))) = q
        rw [iter_comm e q, hback _ (iter_lt hw.lt e q hq)]
        exact ih q hq
    intro p hp
    obtain ⟨hrp, hB⟩ := B p hp
    rw [← hB]
    exact key e _ (hc.lt _ hrp)

/-- From the chain and a test of every product of helpers: the list `R` is complete. -/
theorem complete_of_chain {L : Tab} {b1 b2 b3 b4 : Nat} {U1 U2 U3 U4 : List (Array Nat)} {R : List (Array Nat)}
    (hP : Pl L) (C : Chain L b1 b2 b3 b4 U1 U2 U3 U4)
    (hs : ∀ u, u ∈ U1 ∨ u ∈ U2 ∨ u ∈ U3 ∨ u ∈ U4 → u.size = L.size)
    (T : ∀ u1 ∈ U1, ∀ u2 ∈ U2, ∀ u3 ∈ U3, ∀ u4 ∈ U4, TameA L R (cmp u4 (cmp u3 (cmp u2 u1)))) : Complete L R := by
  intro h hc
  obtain ⟨u1, m1, u2, m2, u3, m3, u4, m4, e⟩ := C.factor hc
  have s1 := hs u1 (Or.inl m1)
  have a1 : ∀ p, p < L.size → ap (cmp u2 u1) p = ap u2 (ap u1 p) := fun p hp => ap_cmp (by rw [s1]; exact hp)
  have a2 : ∀ p, p < L.size → ap (cmp u3 (cmp u2 u1)) p = ap u3 (ap u2 (ap u1 p)) := fun p hp => by
    rw [ap_cmp (by rw [size_cmp, s1]; exact hp), a1 p hp]
  have a3 : ∀ p, p < L.size → ap (cmp u4 (cmp u3 (cmp u2 u1))) p = ap u4 (ap u3 (ap u2 (ap u1 p))) := fun p hp => by
    rw [ap_cmp (by rw [size_cmp, size_cmp, s1]; exact hp), a2 p hp]
  have k1 := C.c1 u1 m1
  have k2 := (C.c2 u2 m2).1
  have k3 := (C.c3 u3 m3).1
  have k4 := (C.c4 u4 m4).1
  have kw : Col L (ap (cmp u4 (cmp u3 (cmp u2 u1)))) := by
    have k := k4.comp (k3.comp (k2.comp k1))
    refine ⟨fun p hp => by rw [a3 p hp]; exact k.lt p hp, ?_, ?_⟩
    · intro p q hp hq hpq
      rw [a3 p hp, a3 q hq] at hpq
      exact k.inj p q hp hq hpq
    · intro i hi
      obtain ⟨j, hj, hl⟩ := k.line i hi
      exact ⟨j, hj, fun p hp => by rw [a3 p (hP.pts i p hp)]; exact hl p hp⟩
  exact tame_of_inverse hc kw (fun p hp => by rw [a3 _ (hc.lt p hp)]; exact e p hp) (T u1 m1 u2 m2 u3 m3 u4 m4)


/-! ### Tests the checker evaluates -/

/-- `a` is a symmetry: `b` undoes it (so it is one-to-one) and line `i` goes into line `js[i]`. -/
def ColOk (L : Tab) (a b js : Array Nat) : Prop :=
  (∀ p, p < L.size → ap a p < L.size ∧ ap b (ap a p) = p) ∧
  ∀ i, i < L.size → js.getD i 0 < L.size ∧ ∀ p ∈ ln L i, ap a p ∈ ln L (js.getD i 0)

instance (L : Tab) (a b js : Array Nat) : Decidable (ColOk L a b js) := by unfold ColOk; infer_instance

theorem col_of_ok {L : Tab} {a b js : Array Nat} (h : ColOk L a b js) : Col L (ap a) := by
  refine ⟨fun p hp => (h.1 p hp).1, ?_, fun i hi => ⟨_, (h.2 i hi).1, (h.2 i hi).2⟩⟩
  intro p q hp hq e
  have h1 := (h.1 p hp).2
  rw [e, (h.1 q hq).2] at h1
  exact h1.symm

def Ord2 (L : Tab) (w : Array Nat) : Prop := ∀ p, p < L.size → ap w (ap w p) = p

instance (L : Tab) (w : Array Nat) : Decidable (Ord2 L w) := by unfold Ord2; infer_instance

def TameOk (L : Tab) (w r c : Array Nat) (e : Nat) : Prop :=
  r.size = L.size ∧ ∀ p, p < L.size → ap r p < L.size ∧ iter (ap w) e (ap c (ap r p)) = ap c p

instance (L : Tab) (w r c : Array Nat) (e : Nat) : Decidable (TameOk L w r c e) := by unfold TameOk; infer_instance

theorem tameA_of_ord2 {L : Tab} {R : List (Array Nat)} {w : Array Nat} (h : Ord2 L w) : TameA L R w := Or.inl h

theorem tameA_of_ok {L : Tab} {R : List (Array Nat)} {w r c : Array Nat} {e : Nat} (hr : r ∈ R) (hc : Col L (ap c))
    (h : TameOk L w r c e) : TameA L R w := Or.inr ⟨r, hr, h.1, ap c, hc, e, h.2⟩

/-- The product of two symmetries stored as arrays is a symmetry. -/
theorem col_cmp {L : Tab} (hP : Pl L) {a b : Array Nat} (ha : Col L (ap a)) (hb : Col L (ap b)) (hs : b.size = L.size) :
    Col L (ap (cmp a b)) := by
  have k := ha.comp hb
  have e : ∀ p, p < L.size → ap (cmp a b) p = ap a (ap b p) := fun p hp => ap_cmp (by rw [hs]; exact hp)
  refine ⟨fun p hp => by rw [e p hp]; exact k.lt p hp, ?_, ?_⟩
  · intro p q hp hq hpq
    rw [e p hp, e q hq] at hpq
    exact k.inj p q hp hq hpq
  · intro i hi
    obtain ⟨j, hj, hl⟩ := k.line i hi
    exact ⟨j, hj, fun p hp => by rw [e p (hP.pts i p hp)]; exact hl p hp⟩

/-! ### From the definitions in `Plane.lean`, and the final statement -/

theorem Col.of_isSymmetry {L : Tab} {g : List Nat} (h : IsSymmetry ⟨L.toList, g⟩) : Col L (Inst.perm ⟨L.toList, g⟩) := by
  obtain ⟨hlen, hlt, hnd, hline⟩ := h
  have hlen' : g.length = L.size := by simpa using hlen
  have hperm : ∀ p (hp : p < L.size), Inst.perm ⟨L.toList, g⟩ p = g[p]'(by omega) := by
    intro p hp
    simp [Inst.perm, hp, hlen']
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [hperm p hp]
    simpa using hlt _ (List.getElem_mem _)
  · intro p q hp hq e
    rw [hperm p hp, hperm q hq] at e
    exact hnd.getElem_inj.mp e
  · intro i hi
    obtain ⟨l', hl', hsub⟩ := hline (ln L i) (by rw [ln_eq hi]; exact List.getElem_mem _)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    have hj' : j < L.size := by simpa using hj
    exact ⟨j, hj', fun p hp => by rw [ln_eq hj']; exact hsub p hp⟩

/-- **Main statement.** `L` is a projective plane, the list `R` is complete for it, and no cap set is carried to
itself by any member of `R`. Then no cap set is carried to itself by any symmetry `g` of the plane, except possibly
when `g` applied twice moves nothing (order 1 or 2). -/
theorem no_capset_of_complete {L : Tab} {q cap : Nat} {R : List (Array Nat)} {g0 : List Nat}
    (hpl : IsPlane ⟨L.toList, g0⟩ q) (hC : Complete L R)
    (hR : ∀ r ∈ R, ¬ ∃ S, CapSet ⟨L.toList, r.toList⟩ cap S)
    {g : List Nat} (hg : IsSymmetry ⟨L.toList, g⟩)
    (hord : ¬ ∀ p, p < L.size → Inst.perm ⟨L.toList, g⟩ (Inst.perm ⟨L.toList, g⟩ p) = p) :
    ¬ ∃ S, CapSet ⟨L.toList, g⟩ cap S := by
  rintro ⟨S, hS⟩
  have hP := Pl.of_isPlane hpl
  rcases hC _ (Col.of_isSymmetry hg) with A | ⟨r, hr, hsz, c, hc, e, B⟩
  · exact hord A
  · refine hR r hr ⟨fun p => S (c p), ?_, ?_⟩
    · intro p
      have hit : ∀ (e y : Nat), S (iter (Inst.perm ⟨L.toList, g⟩) e y) = S y := by
        intro e
        induction e with
        | zero => intro y; rfl
        | succ e ih =>
          intro y
          show S (iter _ e _) = S y
          rw [ih, hS.1]
      show S (c (Inst.perm ⟨L.toList, r.toList⟩ p)) = S (c p)
      have hperm : Inst.perm ⟨L.toList, r.toList⟩ p = ap r p := by simp [Inst.perm, ap]
      rw [hperm]
      by_cases hp : p < L.size
      · rw [← B p hp, hit]
      · have : ap r p = p := by simp [ap, hsz, hp]
        rw [this]
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      have hi' : i < L.size := by simpa using hi
      obtain ⟨j, hj, hperm⟩ := hc.image hP hi'
      have e1 : (L.toList[i]).countP (fun p => S (c p)) = (ln L j).countP S := by
        rw [← ln_eq hi', ← hperm.countP_eq, List.countP_map]
        rfl
      show 1 ≤ (L.toList[i]).countP (fun p => S (c p)) ∧ (L.toList[i]).countP (fun p => S (c p)) ≤ cap
      rw [e1]
      exact hS.2 _ (by rw [ln_eq hj]; exact List.getElem_mem _)

end Erdos1159

#print axioms Erdos1159.no_capset_of_complete
#print axioms Erdos1159.complete_of_chain
