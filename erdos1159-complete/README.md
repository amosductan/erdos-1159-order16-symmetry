# Erdos #1159: Lean check that the list of symmetry types is complete

**The gap this closes.** `../erdos1159-certify/` and `../erdos1159-order3/` prove, one symmetry type at a time, that no
cap-4 set is carried to itself by that symmetry. The list of types came from Python (`../erdos1159/classes.py`), so
"every symmetry of order 3 or more is covered" rested on Python and on a published table of group orders. Here Lean
checks it.

**What is checked, for each of the 14 planes.** Every symmetry of the plane (every one-to-one map on the 273 points
that sends lines into lines) either has order 1 or 2, or has a power that is a conjugate of one of the listed types
of order 3, 4, 5 or 7. In Lean: `Complete L R` in `../LeanMathLab/Erdos1159/Complete.lean`.

**All 14 planes were verified on 2026-12-25, none failed** (`complete.jsonl`). The number of products per plane, an upper
bound on the order of the full symmetry group that equals the published order: SEMI2 73,728; HALL 921,600; DEMP 92,160; LMRH and JOWK 258,048; JOHN 2,304; BBH2 3,840; BBH1 9,216
(each dual the same as its plane). The lists rely on 203 of the 383 types, the ones of order 3, 4, 5 or 7, and each
of the 203 has its own VERIFIED "no cap-4 set" row.

Together with the per-type proofs this gives the statement of the note, by the theorem `no_capset_of_complete` in the
same file (checked by the Lean kernel, standard axioms only): if the table is a plane, the list is complete, and no cap
set is carried to itself by any listed type, then no cap set is carried to itself by any symmetry `g` unless `g`
applied twice moves nothing. That theorem also covers the step "one representative per conjugacy class is enough",
which was an unformalized remark before.

## How it works
Lean never sees a group. It is given four base points and checks three things.

1. **The four base points pin everything down.** A symmetry that fixes all four fixes every point. Lean derives this
   by repeatedly using "the crossing point of two lines goes to the crossing point of their images".
2. **Every possible image of each base point is accounted for.** For base point 1, the file gives helper symmetries
   (each checked to be a symmetry) that undo some images, and Lean proves no symmetry sends base point 1 anywhere
   else. Same for base point 2 among symmetries fixing base point 1, and so on. "No symmetry sends it there" is
   proved by trying every image of the remaining base points and deriving a contradiction each time (in all,
   6,661,134 full choices refuted). Shortcuts cut the work: if a known symmetry carries one case onto a case
   already refuted, it is refuted too.
   From 1 and 2: every symmetry is undone by a product of one helper per base point, so the products are all the
   symmetries there are. Lean proves the group has at most that many elements; that the products are all different,
   so that the count is exactly the group order, is checked only by Python (it isn't needed for the result).
3. **Every product is tested.** For each one Lean checks that it has order 1 or 2, or that a stated power of it
   equals `c r c⁻¹` for a listed type `r` and a symmetry `c` (3,154,944 products over the 14 planes).

`CheckComplete.lean` can print COMPLETE only by building a value whose type is `Complete L R`, for the table `L` and
the list `R` in the file it was given. The rules it may use are the theorems in `Complete.lean`. COMPLETE alone says
nothing about which list was used: a file listing a do-nothing map as a type would pass, and mean nothing. That `R`
is the list whose members each have a VERIFIED "no cap-4 set" row is checked by `complete.py coverage`, in Python, by
hash.

## Files
- `complete.py build PLANE...` writes `work/PLANE.cert`. Not trusted. It stops with an error if some symmetry has no
  power conjugate to a listed type.
- `complete.py run WORKERS` builds what is missing, runs Lean on every plane, appends to `complete.jsonl` (skips
  planes already recorded as COMPLETE), then runs the coverage check. The seconds recorded
  in `complete.jsonl` are per plane, from a run that shared the processor with another job: about 34 minutes for
  each of the two Hall planes, about 10 minutes or less for each of the others. An earlier run with the laptop to itself
  took about 50 minutes in all with 4 workers, about 23 minutes for each Hall plane.
- `complete.py coverage` exits 0 only if every plane has one COMPLETE row for today's plane table and type list, and
  every type the row relies on has a VERIFIED "no cap-4 set" row for the same plane table and map in
  `../erdos1159-certify/certs_lean.jsonl` or `../erdos1159-order3/certs3.jsonl`. Doesn't rerun Lean.
- `controls.py` feeds in 12 wrong files: a changed line table, a helper or shortcut that is not a symmetry, a helper
  left out (a group that is too small), a listed type swapped for another, a product of order 3 or more marked as
  order 2, a wrong type, a wrong power, a wrong shortcut, a script cut short, no deductions, and a file that only
  says COMPLETE. All 12 must fail, each with the message recorded for it in `controls.py`; failing for any other
  reason counts as not rejected (all 12 did, 2026-12-26).
  The helper left out is the one helper for base point 3 that moves anything, with the header changed to match, so
  the file offers half the symmetries. Lean stops with "a full choice of images was not refuted": it meets a real
  symmetry that no helper undoes. That happens in step 2, before any product line is read, so this control does not
  exercise the product lines.

## What this does not prove
- That each line table is the plane it is named after. Unchanged: Lean confirms it is a projective plane of order 16.
  The group orders found here do match the published table, which is evidence for the names, not proof.
- It is a program run, not one kernel theorem: it trusts Lean's compiler and interpreter and the file reader in
  `CheckComplete.lean`. The link from this run to the per-type runs is made by Python comparing SHA-256 hashes of
  the plane table and the maps (`complete.py coverage`).
- Nothing about symmetries of order 2, or sets with no symmetry. The problem is still open.
- No mathematician has reviewed it.
