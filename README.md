# Erdős problem 1159 in fourteen planes of order 16: no cap-4 blocking set has a symmetry of order 3 or more

*Draft of 25 December 2026. Computational result with machine-checked certificates. Not reviewed by a mathematician.*

Archived copy (Zenodo): https://doi.org/10.5281/zenodo.25739067

## Summary

Erdős asked whether there is a constant C such that every finite projective plane has a set of points meeting every
line at least once and at most C times [Er81]. Write c(Π) for the least such C for a plane Π. For the 22 known planes
of order 16, counting gives c ≥ 4, an order-4 subplane gives c ≤ 5, and c = 4 is known for six of them (five non-Desarguesian planes in [B420]; the Desarguesian case was known earlier,
see the prior-art list in [MJ]). For the
other sixteen, c is 4 or 5.

Call a point set that meets every line in 1, 2, 3 or 4 points a *cap-4 set*. This note reports:

> **Result.** Let Π be one of the following fourteen planes of order 16: SEMI2, HALL, DEMP, LMRH, JOWK, JOHN, BBH2,
> the duals of HALL, DEMP, LMRH, JOWK, JOHN and BBH2, and BBH1. No cap-4 set of Π is carried to itself by a
> collineation of Π of order 3 or more. Equivalently: if a cap-4 set exists in Π, every collineation that preserves
> it has order 1 or 2.

The result does **not** decide c(Π) for any plane. Cap-4 sets preserved only by collineations of order 2, or by none,
are not excluded. The Mathon plane and its dual are not covered.

## What was computed

Up to conjugacy in the full collineation group, the fourteen planes have 383 cyclic subgroups of order 3 or more:
343 of order 4 or more and 40 of order 3. For each one, "there is a cap-4 set that is a union of its point orbits" is
a finite yes/no question, written as a formula and refuted by the SAT solver CaDiCaL.

| Planes | Subgroup classes, order ≥ 4 | Order 3 |
|---|---|---|
| SEMI2 | 44 | 4 |
| HALL, dual | 32 each | 3 each |
| DEMP, dual | 21 each | 3 each |
| LMRH, dual | 28 each | 3 each |
| JOWK, dual | 28 each | 3 each |
| JOHN, dual | 16 each | 3 each |
| BBH1 | 27 | 4 |
| BBH2, dual | 11 each | 1 each |
| **Total** | **343** | **40** |

The orders that occur among the 343 are 4 (147 classes), 5 (12), 6 (70), 7 (4), 8 (41), 10 (8), 12 (25), 14 (8),
15 (16), 21 (4), 28 (4) and 30 (4). Only the classes of order 3, 4, 5 and 7 are logically needed: a collineation of
order 3 or more has a power of order 4 or of odd prime order, and 3, 5 and 7 are the only odd primes dividing these
group orders. The other classes are redundant cross-checks.

- **Order 4 and up.** One formula per class, each refuted directly.
- **Order 3.** One formula per class was too hard. Each class is split into cases using the collineations that
  normalize the order-3 subgroup, then by branching on single orbits: 12,302 solver-refuted cases over the 40 classes.

## What is machine-checked, and what is not

Checked in Lean 4 (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`):

1. **The formula means what it should.** `LeanMathLab/Erdos1159/Encode.lean` builds the formula inside Lean from a line
   table and a point map, and proves: if Lean's verified proof checker accepts a refutation of that formula, then no
   point set invariant under the map meets every listed line between 1 and `cap` times (`no_capset_of_check`).
2. **The solver's answers.** Every refutation is an LRAT proof produced by CaDiCaL and accepted by Lean's verified
   checker (`Std.Tactic.BVDecide.LRAT.check`): 343 proofs for order 4 and up (about 238 million proof steps), and
   12,302 for order 3 (about 1.07 billion).
3. **The case splitting for order 3.** `LeanMathLab/Erdos1159/Cases.lean` proves the rules that combine the cases,
   including "by symmetry, assume the first of these orbits is in the set".
4. **The list of classes is complete.** `LeanMathLab/Erdos1159/Complete.lean` defines a collineation as a one-to-one
   map on the points that sends lines into lines, and the run in `erdos1159-complete/` proves for each of the fourteen
   planes: every collineation has order 1 or 2, or has a power that is a conjugate of a listed class of order 3, 4, 5
   or 7 (203 of the 383 classes). Lean does this without trusting any group computation: it checks that four base
   points determine a collineation, that the helper collineations supplied account for every possible image of each
   base point (6,661,134 other choices of images are each refuted), and then tests every one of the resulting
   products (3,154,944 over the fourteen planes). The number of products for each plane is the group order in
   the table under Reproducing (Lean proves the group is no larger; that the products are all different is checked
   in Python and not needed for the Result). The theorem `no_capset_of_complete` (kernel-checked) then gives the Result from items 1 to 5,
   including the step that one representative per conjugacy class suffices.
5. **Each table is a projective plane of order 16 and each map is a collineation of it.** These are plain Lean
   definitions (`Plane.lean`: 273 lines of 17 distinct points, two points on exactly one line, two lines sharing
   exactly one point; the map is one-to-one and sends lines into lines), evaluated by Lean on every instance.

Not checked in Lean, and therefore trusted:

- **The count of 383 classes.** Lean proves that the 203 listed classes of order 3, 4, 5 and 7 are enough for the
  Result. It does not prove that 383 is the exact number of classes, that the listed classes are pairwise
  non-conjugate, or that the lists for the other orders are complete. Those come from Python and are not needed.
- **The planes are the ones named.** The planes are constructed from scratch (translation planes from spreads, the
  others by derivation), not downloaded; the derived ones are stored in `erdos1159/more_planes.json` and loaded from there. Names are assigned by matching group orders, orbit lengths and subplane
  counts with [M] (group orders are in the table under Reproducing). Lean confirms each table is *a* projective plane of order 16, not which one.
- **Steps 2 to 5 are program runs**, not single kernel theorems: they rely on Lean's compiler and interpreter and on
  small file readers. Python scripts launch the runs, record Lean's printed verdicts, and tie the runs to each other
  (plane check, proof check, completeness check) by SHA-256 hashes of the plane table and the maps.

Controls that were run: classes on planes where cap-4 sets are known produce a set, not a refutation; altered line
tables, altered maps, truncated proofs and forged success lines are all rejected; for the completeness check, a
helper symmetry left out so that half the symmetry group is missing, a listed class swapped for another, and ten other wrong inputs are all
rejected. Details are in the READMEs.

**A second search for order 3, by a different system.** On 28 December 2026 the 40 order-3 classes were decided again by
a program written by OpenAI Codex, which was given the line tables and maps (these 40 classes plus three classes on solved planes, unlabelled) and none of our code, method or answers.
It splits each class on one line (7 or 9 cases, 306 in all, no use of the plane's other collineations) and searches by
plain backtracking with no SAT solver. All 40 came back with no set, and the three classes on solved planes each came back with a set that passes a recount on the raw table. This is a second search, not a second
proof: it leaves no machine-checkable certificate and it uses the same input tables. See
`erdos1159-order3/codex-check/PROVENANCE.md`.

## Relation to earlier work

Found in a search of public sources on 25 December 2026 (GitHub, arXiv, the Erdős problem trackers). The problem's
page at erdosproblems.com was read on 26 December 2026: it lists no proof claims and one archived comment, which is
not about planes of order 16. The rest of that site's forum was not searched.

- [B420] gives cap-4 sets in five non-Desarguesian planes of order 16 and reports that a heuristic search found none
  in the other sixteen, without claiming non-existence.
- [MJ] proves c(PG(2,13)) = 5, and in a research note excludes cap-4 sets invariant under 45 particular groups of
  order 4 in a Hall plane of order 16, with DRAT proofs. The present result includes the Hall plane and order 4, so it
  overlaps with and extends that note.
- [ESS83] proves that every plane of order n has such a set with C of order log n.

We found no earlier non-existence statement covering all collineations of order 3 or more for any plane of order 16,
and no Lean-checked certificate for any. That is a report of what a search found, not a claim of priority.

## Reproducing

Requirements: Windows (the scripts as shipped look for `cadical.exe` and use Windows process flags), Lean 4.36.0
(which ships CaDiCaL), Python 3.11 with numpy and numba, and a shell with `mv` (Git Bash or PowerShell). `python` below means Python 3.11 (`py -3.11` on Windows).
From the repository root:

```
lake build
```

To recount the recorded results against freshly rebuilt plane tables (seconds; does not rerun Lean):

```
cd erdos1159-certify
python coverage_lean.py
cd ../erdos1159-order3
python certify3.py coverage
cd ../erdos1159-complete
python complete.py coverage
```

To redo the checks. Both runners skip anything already on record, so move the records aside first:

```
cd erdos1159-certify
mv certs_lean.jsonl certs_lean.recorded.jsonl
python certify_lean.py T1 T3 dT3 T4 dT4 T5 dT5 T6 dT6 D1 dD1 D2 dD2 D3 T7
python structure.py
python coverage_lean.py
cd ../erdos1159-order3
mv certs3.jsonl certs3.recorded.jsonl
python certify3.py run 3
python structure3.py
python certify3.py coverage
cd ../erdos1159-complete
mv complete.jsonl complete.recorded.jsonl
python complete.py run 4
```

Order 4 and up took about 80 minutes here, order 3 about 7.4 processor-hours, and the completeness check about 50
minutes with 4 workers when the laptop ran nothing else (the run recorded in `complete.jsonl` shared the processor
with another job and took about 34 minutes for each Hall plane, against about 23). `structure.py` and `structure3.py`
evaluate the plane and collineation definitions (about a minute and about 20 seconds).

The recorded results are `erdos1159-certify/certs_lean.jsonl` (348 rows: the 343 above plus 5 classes on DSFP, a plane
where cap-4 sets are known; these are true refutations kept as extra checks), `erdos1159-certify/structure.jsonl`,
`erdos1159-order3/certs3.jsonl` (40 rows), `erdos1159-order3/structure3.jsonl` and `erdos1159-complete/complete.jsonl`
(14 rows, one per plane). Each row carries the SHA-256 of
the instance it certifies. `erdos1159/results.jsonl` is the original solver sweep; it also keeps "?" rows from early
attempts that timed out on classes settled later.

Names used in the files, with the order of the full collineation group as computed by `erdos1159/classes.py` (each
agrees with [M]; for the fourteen planes of the Result, Lean's completeness check confirms the group is no larger); a leading `d` means the dual plane:

| File name | Plane | Group order |
|---|---|---|
| T1 | SEMI2 | 73,728 |
| T3 | HALL | 921,600 |
| T4 | DEMP | 92,160 |
| T5 | LMRH | 258,048 |
| T6 | JOWK | 258,048 |
| T7 | DSFP | 55,296 |
| D1 | JOHN | 2,304 |
| D2 | BBH2 | 3,840 |
| D3 | BBH1 | 9,216 |

LMRH and JOWK have the same group order; they are told apart by the share of quadrangles that generate a Fano
subplane (`erdos1159/spreads.json`), which matches the order-2 subplane counts in [M].

## Open

- The 102 classes of subgroups of order 2 on these planes. Sampling suggests thousands of processor-hours with the
  present case-splitting; a short pilot of other methods (`erdos1159-order2/`) found nothing faster.
- Sets with no symmetry at all.
- The Mathon plane and its dual.

## How this was made

The mathematics, programs and text were produced by Claude (Anthropic; Claude Fable 5.2 in Claude Code), directed by
the repository owner, who is not a mathematician. Independent Claude sessions reviewed the work and re-ran samples
with a different solver. No human mathematician has checked it. Corrections are welcome through the repository's
issue tracker.

## License

Code and data: MIT License (`LICENSE`). Text: CC BY 4.0 (`LICENSE-TEXT.md`).

## References

- [Er81] P. Erdős, On the combinatorial problems which I would most like to see solved, Combinatorica 1 (1981) 25–42.
- [ESS83] P. Erdős, R. Silverman, A. Stein, Intersection properties of families containing sets of nearly the same
  size, Ars Combinatoria 15 (1983) 247–259.
- [M] G. E. Moorhouse, Projective planes of order 16, https://ericmoorhouse.org/pub/planes16/
- [B420] backlands420, erdos-1159-order16, https://github.com/backlands420/erdos-1159-order16 (December 2026).
- [MJ] Joaquim Manji Jung (joaquimmj), erdos-1159, https://github.com/joaquimmj/erdos-1159 (December 2026), including
  `notes/research/2026-12-12_wave25_nondesarguesian`.
