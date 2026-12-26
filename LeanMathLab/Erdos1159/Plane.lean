import LeanMathLab.Erdos1159.Encode

/-!
# What "a projective plane of order q" and "a symmetry of it" mean here

These are plain definitions, written so that Lean can evaluate them directly on a concrete table
(`decide`). The runner `erdos1159-certify/CheckPlane.lean` evaluates exactly these, with no separate checking code.
-/

namespace Erdos1159

/-- Among the lines `La` (the lines through point `a`), every other point below `n` lies on exactly one. -/
def MeetsOnce (La : List (List Nat)) (a n : Nat) : Prop :=
  ∀ b ∈ List.range n, a ≠ b → La.countP (fun l => decide (b ∈ l)) = 1

instance (La : List (List Nat)) (a n : Nat) : Decidable (MeetsOnce La a n) := by
  unfold MeetsOnce; infer_instance

/-- Every line after the first in the list shares exactly one point with the first, and the same
holds for the rest of the list: so any two lines at different positions share exactly one point. -/
def LinesMeetOnce : List (List Nat) → Prop
  | [] => True
  | l :: rest => (∀ l' ∈ rest, l.countP (fun p => decide (p ∈ l')) = 1) ∧ LinesMeetOnce rest

instance : (ls : List (List Nat)) → Decidable (LinesMeetOnce ls)
  | [] => isTrue trivial
  | l :: rest => by
    have := instDecidableLinesMeetOnce rest
    unfold LinesMeetOnce; infer_instance

/-- The table is a projective plane of order `q`: there are `q*q + q + 1` lines and the points are
the numbers below that same count; every line lists `q + 1` different points; any two different
points lie together on exactly one line (for each point `a`: among the lines through `a`, every
other point lies on exactly one); and any two different lines share exactly one point. (The last
condition follows from the others by counting; it is stated anyway so nothing rests on that argument.) -/
def IsPlane (I : Inst) (q : Nat) : Prop :=
  2 ≤ q ∧ I.lines.length = q * q + q + 1 ∧
  (∀ l ∈ I.lines, l.length = q + 1 ∧ l.Nodup ∧ ∀ p ∈ l, p < I.lines.length) ∧
  (∀ a ∈ List.range I.lines.length,
    MeetsOnce (I.lines.filter fun l => decide (a ∈ l)) a I.lines.length) ∧
  LinesMeetOnce I.lines

instance (I : Inst) (q : Nat) : Decidable (IsPlane I q) := by unfold IsPlane; infer_instance

/-- The map moves the points among themselves one-to-one, and the image of every line lies inside
a line. (In a plane, lines all have the same number of points, so the image is then that whole line.) -/
def IsSymmetry (I : Inst) : Prop :=
  I.g.length = I.lines.length ∧ (∀ p ∈ I.g, p < I.lines.length) ∧ I.g.Nodup ∧
  ∀ l ∈ I.lines, ∃ l' ∈ I.lines, ∀ p ∈ l, I.perm p ∈ l'

instance (I : Inst) : Decidable (IsSymmetry I) := by unfold IsSymmetry; infer_instance

end Erdos1159
