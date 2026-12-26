# Erdos #1159, order-2 symmetries: pilot (2026-12-25)

**Status: pilot only. No order-2 type is settled. Nothing here is a result.**

Background is in `../erdos1159/README.md`. The open cases there are 102 symmetry types of order 2 (a symmetry that
undoes itself when applied twice) and sets with no symmetry. That project's sampling (`../erdos1159/estimate_order2.txt`,
11 types) put its own case-splitting method at about 1 to 300 processor-hours per type, with large error bars.

This folder tested whether a different one-shot method beats that on the cheapest sampled type, T3 type 0
(estimated there at 1.1 processor-hours, standard error 0.37).

| Test | Script | Limit | Outcome |
|---|---|---|---|
| CaDiCaL, plus clauses that discard any candidate set that one of the 6,144 symmetries would make larger in the first 30 positions compared | `pilot.py T3 0 30 900 max` | 15 min, 1 core | timed out |
| Same, discarding those a symmetry would make smaller | `pilot.py T3 0 30 900 min` | 15 min, 1 core | timed out |
| Counting solver (OR-tools CP-SAT 9.15), no extra clauses | `cpsat.py T3 0 0 900 3` | 15 min, 3 cores | timed out |
| Counting solver plus the "largest picture" clauses (8 positions each) | `cpsat.py T3 0 8 900 3` | 15 min, 3 cores | timed out |

What this does and doesn't show:
- None of the four finished, so none is shown to be faster than the existing method. The limits (0.25 and 0.75
  processor-hours) were below the 1.1-hour estimate, so the tests don't show these methods are slower either.
- A timeout says nothing about whether a set exists.
- Checked by a reviewing Claude session (2026-12-25) on order-6 types with known answers: one type with a known set still gives
  "set exists" and three ruled-out types still give "no set", with and without the extra clauses. Not checked on any
  order-2 type, because none has a known answer that finishes quickly.

Rough size of the full job, from the other project's 11 samples only: they sum to 478 processor-hours, about 43 per
type; 102 types at that rate is about 4,400 processor-hours, roughly 23 days on an 8-core machine running flat out.
One sample (305 hours, standard error 240) supplies most of that total, and the 11 samples are the first few types on
four planes, not a random draw, so the true figure could easily be half or several times that.

`pilot.py` reuses the other project's code read-only (`../erdos1159/exact.py`, `classes.py`, `search.py`, `sweep.py`);
its `setup` is copied from `../erdos1159/estimate_order2.py`. `cpsat.py` needs `pip install ortools`.
