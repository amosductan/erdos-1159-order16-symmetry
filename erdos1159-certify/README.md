# Erdos #1159: Lean-checked proofs for the "ruled out" verdicts

Two layers. The first re-proves the sweep's own formulas. The second, added the same day, builds the formula inside Lean
with a proof that it means what we say, so Python no longer has to be trusted for that step. The problem itself is still open:
these proofs firm up "no cap-4 set with a symmetry of order 4 or more in 14 planes", they do not find or exclude a set outright.

Built 2026-12-25 alongside `../erdos1159/`. This folder reads that folder and writes nothing there.

## Words used
A "cap-4 set" is a set of points that every line of the plane meets at least once and at most 4 times. A "symmetry type"
is one way such a set could be symmetric ("order 3" means a symmetry that returns to the start after 3 steps); each type gives a yes/no formula for the solver. "UNSAT" means the solver
found the formula has no solution, so no cap-4 set has that symmetry. "LRAT" and "DRAT" are file formats for the solver's
proof of that. PG(2,q) is the standard plane with q+1 points on each line. A "case split" breaks one hard formula into many easier ones.

## What this adds
`../erdos1159/results.jsonl` records 348 symmetry types as ruled out (UNSAT) by the CaDiCaL solver, with no proof kept.
Here each one is solved again with a written proof (LRAT format), and the proof is checked by Lean's own verified
checker. **All 348 were accepted, none rejected** (`certs.jsonl`; `py -3.11 coverage.py` rebuilds every formula, compares it with
the certified one by sha256, recounts, and exits 0).
343 of them are on the 14 undecided planes covered there; the other 5 are on T7 (dsfp), a plane where sets are already known.

- `certify.py PLANE...` rebuilds each formula with the sweep's own code, has CaDiCaL write the proof, runs the check. Resumable: a type is skipped only when an accepted proof
  of the identical formula is on file; a failed or timed-out type is tried again the next time its plane is named.
- `CheckLrat.lean` reads formula and proof and calls `Std.Tactic.BVDecide.LRAT.check`. Lean's library proves
  (`LRAT.check_sound`) that when it returns true the formula has no solution.
- `certs.jsonl` one line per type: plane, type id, group, formula size, sha256 of the formula, proof size, `lean: true`.
  Proof files (up to 445 MB each) are deleted after checking; rerun `certify.py` to regenerate one.

## Second layer: the formula itself is now built and proved faithful in Lean
The check above still trusted Python to write the right formula. This layer removes that.

- `../LeanMathLab/Erdos1159/Encode.lean` defines the question in Lean (`CapSet`: a point set that a given symmetry
  carries to itself and that every line meets 1 to `cap` times), defines the formula (`encode`), and proves
  `no_capset_of_check`: if the verified checker accepts a proof for that formula, no such set exists. The theorem is
  checked by the Lean kernel and uses only the three standard axioms (`lake build LeanMathLab.Erdos1159.Encode` prints them).
- `Check1159.lean` is the runner. For each symmetry type it reads the plane's line table and the symmetry, checks in Lean
  that the table is a projective plane of order 16 (273 points, 273 lines, 17 points per line, every two points on
  exactly one line) and that the map is a symmetry of it, builds the formula with `encode`, has CaDiCaL prove it, and
  checks that proof. Python (`instances.py`, `certify_lean.py`) only hands over the table, the map, the cap (4) and which
  lines to write out (one per group of lines the symmetry moves among themselves; leaving lines out is proved harmless).
- Result (2026-12-25): **all 348 verified, none failed** (`certs_lean.jsonl`). `py -3.11 coverage_lean.py` recounts, checks each row
  is for the plane table and symmetry that today's files give, and exits 0. It does not rerun Lean; `certify_lean.py` does
  (about 80 minutes for everything, two planes' worth at a time).
- The formula here is a simpler one than the sweep's (no helper variables), chosen because it is easy to prove right.
  So this is also an independent re-solve of every verdict with a different formula.
- Controls (2026-12-25): a type where a set is known to exist gets no proof; a line table with two points swapped is
  refused as not a plane; a map with two entries swapped is refused as not a symmetry; writing out too few lines gets no proof.

### Plane and symmetry by definition, not by checking code
`../LeanMathLab/Erdos1159/Plane.lean` states in Lean what it means for a table to be a projective plane of order `q`
(`IsPlane`: `q*q + q + 1` lines and points, `q + 1` different points on every line, any two points on exactly one line,
any two lines sharing exactly one point)
and for a map to be a symmetry of it (`IsSymmetry`: one-to-one on the points, every line sent into a line).
`CheckPlane.lean` has Lean evaluate those two definitions themselves on each table and map, so there is no separate
checking code to get wrong. `py -3.11 structure.py` runs it for every certified instance (about a minute) and writes
`structure.jsonl`: all 348 are true for both, at order 16, on the same instance text (matched by sha256) that
`certs_lean.jsonl` certifies. `coverage_lean.py` requires this. Controls: two points swapped in a line table gives
plane false; two entries of the map swapped gives symmetry false. The runner `Check1159.lean` still carries its own
faster checks (`planeCheck`, `symCheck`), kept as they were when the 348 were run.

What this layer still does not prove:
- That each line table is the plane it is named after (semi2, Hall, ...). Lean confirms each is *a* plane of order 16;
  the names come from matching published summary numbers, in Python.
- That the list of symmetry types is complete, which is what turns "none of these 348 types" into "no symmetry of
  order 4 or more": not in this folder, but Lean now checks it in `../erdos1159-complete/`.
- The runs themselves are programs, not kernel theorems: they trust Lean's interpreter and the small file reader that
  `Check1159.lean` and `CheckPlane.lean` each carry. The two runs are tied together in Python, by the sha256 of the
  instance text.
- The kernel-checked theorem holds for any list of lines and any map; "is a plane" and "is a symmetry" are separate
  facts about each table, established by evaluating the definitions (section just above).
- Nothing is proved *about* `IsPlane` and `IsSymmetry`; they are definitions to be read. `IsPlane` states both
  textbook conditions (two points share exactly one line, two lines share exactly one point). That a one-to-one map
  sending each line into a line sends it onto that whole line follows because all lines have the same number of
  points; that step is proved in `../LeanMathLab/Erdos1159/Complete.lean` (`Col.image`), not in this folder. The runner's older checks `planeCheck` and `symCheck` have no proof either; the
  definitions are evaluated in their place.
- The order-3 classes are not covered here; they are checked in `../erdos1159-order3/`.

## First layer: what it does and doesn't prove
- Checked: each of the 348 formulas has no solution. A wrong solver answer would be caught here.
- Not checked in Lean: that the formulas say the right thing. Building the planes, listing the symmetry types and
  writing the formula (`planes.py`, `derive.py`, `classes.py`, `exact.cnf`) are Python. An error there would pass this check.
- The check runs the verified checker as a program (`lean --run`), so it also trusts Lean's interpreter and the
  file reader in `CheckLrat.lean`. It is not a theorem in the Lean kernel.
- Controls (2026-12-25, T4 type #17): the same proof is rejected after flipping one sign in a clause the proof uses, after
  removing a clause, and after removing a proof step. A solvable formula with a forged proof is rejected too.
- If `results.jsonl` or the type lists change, run `coverage.py`: it fails on any type whose formula no longer matches.
  Then rerun `certify.py` for those planes; it re-proves any formula that changed.
- `CheckLrat.lean` expects one clause per line, which is how `certify.py` writes them. Don't point it at other files.
- The sweep kept no formula hashes, so this shows the verdicts hold for the formulas its code builds today.

## Two probes that did not pay off (`probes/`)
- `focus.py`: search with no symmetry assumed (pick a broken line, fix it, reweight). Finds the 21-point set of order 11
  in 3 seconds. On semi4 (T2), where 30-point sets exist, 43 runs of 3 million steps each all stopped one line short.
  So it cannot find known sets either, and a miss on the undecided planes would say nothing. Not run on them.
- `ilp.py`: integer programming (HiGHS, in scipy) on one open order-3 type (T1 #12), split by set size k = 25..44.
  k = 25 is infeasible in 6 seconds; k = 26 to 44 each ran out of a 20-second limit, and 30 and 40 out of 60 seconds too.
  Order 3 needs a real case split, as was done for PG(2,13) (github.com/joaquimmj/erdos-1159), not a bigger time limit.

## Prior work
See the top-level note for what a search of public sources found on 2026-12-25. In short: one earlier note excludes
cap-4 sets under 45 groups of order 4 in a Hall plane of order 16 (github.com/joaquimmj/erdos-1159, DRAT proofs);
nothing was found covering all symmetries of order 3 or more, and no Lean-checked certificate.
Set-size window for a cap-4 set, by counting (recomputed here): 25 to 44 points at order 16, 27 to 46 at order 17.
