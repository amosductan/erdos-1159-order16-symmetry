import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Erdos #1159: from "the solver's formula has no solution" to "no such point set exists"

A finite plane is given as a list of lines, each line a list of point numbers, together with one
map `g` on points (a symmetry). We ask for a set of points `S` that `g` maps to itself and that
every line meets at least once and at most `cap` times.

`encode` writes that question as a yes/no formula. `no_capset_of_check` proves: if Lean's verified
proof checker accepts a proof that the formula has no solution, then no such set exists.

Nothing here is specific to order 16 or to `cap = 4`.
-/

open Std.Sat Std.Tactic.BVDecide

namespace Erdos1159

/-- Lines (each a list of point numbers) and a map on points, `p ↦ g[p]`. -/
structure Inst where
  lines : List (List Nat)
  g : List Nat

/-- The map on points. Numbers outside the table are left where they are. -/
def Inst.perm (I : Inst) (p : Nat) : Nat := I.g.getD p p

/-- `S` (as a yes/no answer per point) is carried to itself by the map, and every line holds
at least 1 and at most `cap` of its points. -/
def CapSet (I : Inst) (cap : Nat) (S : Nat → Bool) : Prop :=
  (∀ p, S (I.perm p) = S p) ∧ ∀ l ∈ I.lines, 1 ≤ l.countP S ∧ l.countP S ≤ cap

/-- All ways to choose `k` entries of a list, in order. -/
def subsLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsLen k xs).map (x :: ·) ++ subsLen (k + 1) xs

theorem subsLen_spec {α : Type} : ∀ (k : Nat) (l s : List α),
    s ∈ subsLen k l → s.Sublist l ∧ s.length = k
  | 0, l, s, h => by
    cases l <;> simp [subsLen] at h <;> subst h <;> simp
  | _ + 1, [], s, h => by simp [subsLen] at h
  | k + 1, x :: xs, s, h => by
    simp only [subsLen, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · have := subsLen_spec k xs t ht
      exact ⟨this.1.cons_cons x, by simp [this.2]⟩
    · have := subsLen_spec (k + 1) xs s h
      exact ⟨this.1.cons x, this.2⟩

/-- The lines chosen for the formula, by position. A position past the end is skipped. -/
def pick (I : Inst) (reps : List Nat) : List (List Nat) := reps.filterMap (fun i => I.lines[i]?)

theorem mem_lines_of_mem_pick {I : Inst} {reps : List Nat} {l : List Nat} (h : l ∈ pick I reps) :
    l ∈ I.lines := by
  simp only [pick, List.mem_filterMap] at h
  obtain ⟨i, _, hi⟩ := h
  exact List.mem_of_getElem? hi

/-- For one line: "some point of the line is chosen", and for every `cap + 1` points of the line,
"not all of these are chosen". -/
def lineClauses (cap : Nat) (l : List Nat) : List (List (Literal Nat)) :=
  l.map (·, true) :: (subsLen (cap + 1) l).map (·.map (·, false))

/-- For each point `p`: "if `p` is chosen then so is its image". -/
def invClauses (I : Inst) : List (List (Literal Nat)) :=
  (List.range I.g.length).map fun p => [(p, false), (I.perm p, true)]

/-- The whole formula as a list of clauses. `reps` says which lines to write out; leaving lines
out can only make the formula easier to satisfy, so it cannot produce a wrong "no solution". -/
def clauses (I : Inst) (cap : Nat) (reps : List Nat) : List (List (Literal Nat)) :=
  invClauses I ++ (pick I reps).flatMap (lineClauses cap)

def ofClauses (cs : List (List (Literal Nat))) : CNF Nat :=
  cs.foldl (fun f c => f.add (CNF.Clause.ofLiterals c)) CNF.empty

/-- The formula handed to the solver and to the proof checker. -/
def encode (I : Inst) (cap : Nat) (reps : List Nat) : CNF Nat := ofClauses (clauses I cap reps)

theorem sat_foldl (a : Nat → Bool) : ∀ (cs : List (List (Literal Nat))) (f : CNF Nat),
    f.Sat a → (∀ c ∈ cs, ∃ lit ∈ c, a lit.1 = lit.2) →
    (cs.foldl (fun f c => f.add (CNF.Clause.ofLiterals c)) f).Sat a
  | [], f, hf, _ => hf
  | c :: cs, f, hf, h => by
    apply sat_foldl a cs
    · rw [CNF.sat_add]
      obtain ⟨lit, hlit, heq⟩ := h c (by simp)
      refine ⟨CNF.Clause.sat_of_mem_of_eq (lit := lit) ?_ heq, hf⟩
      rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals]
      exact hlit
    · intro c' hc'
      exact h c' (by simp [hc'])

/-- A set with the required properties makes every "if `p` then its image" clause true. -/
theorem inv_sat {I : Inst} {cap : Nat} {S : Nat → Bool} (hS : CapSet I cap S) :
    ∀ c ∈ invClauses I, ∃ lit ∈ c, S lit.1 = lit.2 := by
  intro c hc
  simp only [invClauses, List.mem_map, List.mem_range] at hc
  obtain ⟨p, _, rfl⟩ := hc
  cases hp : S p
  · exact ⟨(p, false), by simp, hp⟩
  · exact ⟨(I.perm p, true), by simp, by simp [hS.1 p, hp]⟩

/-- If a line holds at most `cap` chosen points, any `cap + 1` of its points include one not chosen. -/
theorem sub_sat {cap : Nat} {S : Nat → Bool} {l s : List Nat} (hl : l.countP S ≤ cap)
    (hsub : s.Sublist l) (hlen : s.length = cap + 1) : ∃ x ∈ s, S x = false := by
  have hle : s.countP S ≤ cap := Nat.le_trans (hsub.countP_le (p := S)) hl
  have hne : s.countP S ≠ s.length := by omega
  have : ¬ ∀ x ∈ s, S x = true := fun hall => hne (List.countP_eq_length.mpr hall)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp this
  obtain ⟨hxs, hSx⟩ := Classical.not_imp.mp hx
  exact ⟨x, hxs, by simpa using hSx⟩

/-- If a line holds at least one chosen point, here it is. -/
theorem least_sat {S : Nat → Bool} {l : List Nat} (hl : 1 ≤ l.countP S) : ∃ x ∈ l, S x = true :=
  List.countP_pos_iff.mp hl

/-- A set with the required properties makes every clause of the formula true. -/
theorem clauses_sat (I : Inst) (cap : Nat) (reps : List Nat) (S : Nat → Bool)
    (hS : CapSet I cap S) : ∀ c ∈ clauses I cap reps, ∃ lit ∈ c, S lit.1 = lit.2 := by
  intro c hc
  simp only [clauses, List.mem_append, List.mem_flatMap] at hc
  rcases hc with hc | ⟨l, hl, hc⟩
  · exact inv_sat hS c hc
  · have hline := hS.2 l (mem_lines_of_mem_pick hl)
    simp only [lineClauses, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨x, hx, hSx⟩ := least_sat hline.1
      exact ⟨(x, true), List.mem_map.mpr ⟨x, hx, rfl⟩, hSx⟩
    · obtain ⟨hsub, hlen⟩ := subsLen_spec _ _ _ hs
      obtain ⟨x, hxs, hSx⟩ := sub_sat hline.2 hsub hlen
      exact ⟨(x, false), List.mem_map.mpr ⟨x, hxs, rfl⟩, hSx⟩

/-- If an assignment makes every listed clause true, it satisfies the formula built from them. -/
theorem sat_ofClauses (a : Nat → Bool) (cs : List (List (Literal Nat)))
    (h : ∀ c ∈ cs, ∃ lit ∈ c, a lit.1 = lit.2) : (ofClauses cs).Sat a :=
  sat_foldl a cs _ CNF.sat_empty h

/-- A set with the required properties satisfies the formula. -/
theorem sat_encode (I : Inst) (cap : Nat) (reps : List Nat) (S : Nat → Bool)
    (hS : CapSet I cap S) : (encode I cap reps).Sat S :=
  sat_ofClauses S _ (clauses_sat I cap reps S hS)

/-- If the formula has no solution, there is no such set. -/
theorem no_capset_of_unsat (I : Inst) (cap : Nat) (reps : List Nat)
    (h : (encode I cap reps).Unsat) : ¬ ∃ S, CapSet I cap S := by
  rintro ⟨S, hS⟩
  have hsat := sat_encode I cap reps S hS
  have := h S
  simp [CNF.Sat] at hsat
  simp [hsat] at this

/-- **Main statement.** If Lean's verified proof checker accepts `proof` for the formula,
there is no point set that the map carries to itself and that every line meets 1 to `cap` times. -/
theorem no_capset_of_check (I : Inst) (cap : Nat) (reps : List Nat)
    (proof : Array LRAT.IntAction) (h : LRAT.check proof (encode I cap reps) = true) :
    ¬ ∃ S, CapSet I cap S :=
  no_capset_of_unsat I cap reps (LRAT.check_sound proof _ h)

end Erdos1159

#print axioms Erdos1159.no_capset_of_check
