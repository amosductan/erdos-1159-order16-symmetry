# Erdos #1159: cap-4 sets in the known planes of order 16

**Question here.** A plane of order 16 has 273 points and 273 lines. Is there a point set meeting every line at
least once and at most 4 times (a "cap-4 set")? 22 planes are known. Others had settled 6 (all yes); 16 were undecided.

## Result (2026-12-25)
**No new cap-4 set was found.** All 16 planes stay undecided. What the work does show, for 14 of the 16:

> Every symmetry of a cap-4 set in these planes, other than the identity, has order 2.

| Planes (name here) | Ruled out, order 4+ | Ruled out, order 3 | Left open |
|---|---|---|---|
| semi2 (T1) | 44 | 4 | 10 of order 2 |
| Hall and dual (T3, dT3) | 32 each | 3 each | 5 of order 2 each |
| Dempwolff and dual (T4, dT4) | 21 each | 3 each | 6 of order 2 each |
| lmrh and dual (T5, dT5) | 28 each | 3 each | 7 of order 2 each |
| jowk and dual (T6, dT6) | 28 each | 3 each | 7 of order 2 each |
| john and dual (D1, dD1) | 16 each | 3 each | 10 of order 2 each |
| bbh1 (D3) | 27 | 4 | 10 of order 2 |
| bbh2 and dual (D2, dD2) | 11 each | 1 each | 6 of order 2 each |

A "type" is a cyclic symmetry group up to equivalence. The types are computed in Python from the plane's full symmetry
group; all the group orders match the public table. Lean proves that the 203 types of order 3, 4, 5 and 7 are enough
for the result (`../erdos1159-complete/`). It doesn't prove that the lists for other orders are complete or that 383
is the exact count; see "Not checked in Lean" in the note.
The Mathon plane and its dual aren't covered: they can't be reached by the construction used here.

**Order 3** (40 types) was too hard to solve in one piece, so `order3.py` splits each type into cases, using the plane's
leftover symmetry and then look-ahead branching. The solver refuted 12,302 cases and the rest were contradictory outright.
Three types on solved planes, run the same way, each produced a set. All 37 order-3 sets that our own annealing
found on solved planes (23 types) also pass through the splitting without falling between cases. This agrees with the annealing search, which with 90 seconds
per type found sets in 23 of 25 types on solved planes and in 0 of these 40.

**Order 2** (102 types) and sets with no symmetry are open. The annealing search misses known sets there, so its misses say
nothing. Sampling 11 order-2 types gave estimates from about 1 to 300 processor-hours each, with large error bars
(`estimate_order2.py`, output in `estimate_order2.txt`).

PG(2,17) and PG(2,19), the other undecided targets, looked poor in annealing (lowest penalties 14 and up in the types tried, 15 to 20 seconds each).

## How far to trust it
- The "ruled out" verdicts come from the CaDiCaL solver. This folder keeps no proofs, but every one of these
  verdicts has since been proved again with a Lean-checked proof: order 4+ in `../erdos1159-certify/`, order 3 in
  `../erdos1159-order3/`. That the list of symmetry types is complete is also checked in Lean now (`../erdos1159-complete/`). Not proved in Lean: the planes' names. For order 4+, a reviewing Claude session re-solved a sample of 42 with a different solver: 38 agreed, 4 ran out of time, none disagreed.
  For order 3, a reviewing Claude session replayed all 40 case trees and re-solved about 135 cases with a different solver: one ran out of time, none disagreed.
  On 28 Dec 2026 a program written by OpenAI Codex without sight of this code decided all 40 order-3 types again, with its own
  case split and no SAT solver: 40 of 40 agree (`../erdos1159-order3/codex-check/PROVENANCE.md`).
- Every set found is recounted on the raw line table. Known answers were reproduced: order 11 (21 points), semi4, dsfp, bbs4.
- Planes are built from their definitions, not downloaded, and checked to be projective planes. Names come from matching
  orbit lengths and subplane counts to the public summary table at ericmoorhouse.org/pub/planes16.
- Prior work: see the top-level note for what a search of public sources found. Not reviewed by a mathematician.

## Files
`planes.py` translation planes. `derive.py` planes derived from them. `classes.py` exact symmetry list.
`exact.py` solver step and quick look. `sweep.py` runs it over all types into `results.jsonl`.
`split.py`, `order3.py` order-3 case splitting, into `order3.jsonl`; refuted cases are in `cases/`. `search.py`, `hunt.py` annealing, into `hunt.jsonl`.
