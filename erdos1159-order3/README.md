# Erdos #1159: Lean-checked proofs for symmetries of order 3

**What is checked.** For each of the 40 order-3 symmetry types on the 14 undecided planes of order 16 covered in
`../erdos1159/`, Lean confirms: no point set that this symmetry carries to itself meets every line 1 to 4 times.
**All 40 types were verified on 2026-12-25, none failed:** 12,302 cases, about 1.07 billion proof steps (`certs3.jsonl`).

Order 4 and up is covered the same way by `../erdos1159-certify/`. The problem itself is still open: sets whose only symmetry
has order 2, or that have none, are not excluded.

**Second, independent search (28 Dec 2026).** A program written by OpenAI Codex, given only the line tables and maps (the 40 types plus 3 control types on solved planes, unlabelled) and
none of this project's code, method or answers, decided all 40 types again with a different split (7 or 9 cases a type, no
use of the plane's leftover symmetry) and a plain backtracking search with no SAT solver: 40 of 40 "no such set", and a set
found in each of the 3 controls. It is a second search, not a second proof, and it shares the
input tables with this folder. Details, limits and how to rerun it: `codex-check/PROVENANCE.md`.

## How it works
One formula per type is too hard for the solver, so each type is split into cases (12,302 in all). Lean doesn't trust the
splitting. `../LeanMathLab/Erdos1159/Cases.lean` defines `No I cap x` ("no such set agrees with the choices in x") and proves the
only rules that can produce it: a broken line, a forced point, an in/out split, a split by leftover symmetry, and a case
refuted by a solver proof that Lean's verified checker accepts. The Lean kernel checks these rules; they use only the
standard axioms.

`CheckCases.lean` walks a script for one type and must build a real proof of the final statement to return at all, because
that is its return type. A wrong script, solver answer or proof file can only cause a failure.

## Files
- Build first: `bash scripts/lean_wsl.sh build LeanMathLab.Erdos1159.Cases` (`certify3.py run` does this itself).
- `trees.py` writes the script for a type, stopping exactly at the cases saved in `../erdos1159/cases/`. Not trusted.
- `certify3.py run WORKERS` checks every type into `certs3.jsonl` (resumable). `certify3.py coverage` recounts against today's
  plane tables and type list, and exits 0 only if nothing is missing. It doesn't rerun Lean.
- `structure3.py` checks each table is a plane of order 16 and each map a symmetry of it (about 20 seconds).
- `controls.py` feeds in wrong inputs: a changed line table, a changed symmetry, a false forced value, the wrong line as a reason,
  a symmetry that breaks the case, a script cut short, too few lines, a fake success line, and a case holding a known set. All must fail (they did, 2026-12-25).

## What this does not prove
- That the list of 40 types is complete: not here, but Lean now checks it in `../erdos1159-complete/` (every symmetry of
  order 3 or more has a power that is a conjugate of a listed type of order 3, 4, 5 or 7).
- That each line table is the plane it is named after. Lean confirms it is *a* projective plane of order 16 and that the map is
  a symmetry of it, by evaluating the definitions in `../LeanMathLab/Erdos1159/Plane.lean` (`structure3.py`, results in `structure3.jsonl`).
  That the symmetry has order 3 is checked by ordinary code in `CheckCases.lean`.
- This is a program run, not one kernel theorem: it trusts Lean's compiler and interpreter, and the small file reader in `CheckCases.lean`.
- No mathematician has reviewed it.
