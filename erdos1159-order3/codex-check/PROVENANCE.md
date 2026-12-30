# Order 3, decided a second time by a different system with a different method (28 Dec 2026)

**Result.** A program written by OpenAI Codex, which never saw this project's code, method or answers, decided all 40
order-3 types again: **40 of 40 "no such set", none disagreed, none unreached.** Three types on solved planes were mixed
in unlabelled as controls; it found a set in each, and each set was recounted on the raw line table.

| | Ours (`../../erdos1159/order3.py`, checked by Lean in `..`) | This check |
|---|---|---|
| Written by | Claude sessions | Codex CLI 0.180.0, model `gpt-6.3-astra`, effort high |
| Search | SAT solver (CaDiCaL) on 12,302 cases | Plain backtracking in compiled Python (numba). No SAT solver. |
| How it splits | Leftover symmetry of the plane, then look-ahead | One line, by the first orbit on it that is in the set: 7 or 9 cases a type, 306 in all. No use of the plane's symmetry beyond g. |
| Unknowns | One per orbit of g on points | The same (forced by the question) |
| Work | about 5.9 hours of search (the `seconds` in `order3.jsonl`, 40 types); 7.4 one-core hours to prove it again and check it in Lean (`certify3.py coverage`) | 37 minutes (run times of the 43 instances added up, three running at once on a busy laptop), 5.49 billion steps in the 40 "no" answers |

## Why this was done
An outside review (Erdős Problem a Day, 28 Dec 2026) gave the write-up PARTIAL: it confirmed the group orders, the 383
classes, the type list and the 14 planes, and every proof it replayed, but said the 40 order-3 types rested on our own
case splitting alone, of which it replayed 4. It asked for all 40 to be refuted independently, by a different split or
a different solver. This is a different split, a different search and a different author.

## What Codex was given
`PROMPT.md` (the whole prompt) and the 43 files in `run/sources/instances/`: a line table and a point map g each, under
neutral names in shuffled order. Nothing else: no plane names, no answers, no hint of which were controls, none of our
code. Web search was off. It was told one fact about method: a single SAT call had been seen not to finish, and CaDiCaL
was not to be used.

## What ran
1. Codex wrote `codex/decide.py`, `codex/check_yes.py`, `codex/selftest.py` and `codex/METHOD.md`, and tried four
   instances itself (`codex/results_codex_own_tests.jsonl`).
2. We then ran `decide.py`, unchanged (SHA-256 starts `5323b33d100ad774` as stored in this repository; our working copy
   starts `53da35f65b39940d` because its last line ends in a Windows line break, one extra byte, with no other difference), on all 43 in a separate folder through
   `run/runner.py`, which enforces 4 GiB of memory and a time limit per instance and passes the program only the file
   name. 3 at a time, 12:03 to 12:15 PM ET. Peak memory 123 MiB; the slowest instance took 127 seconds. The four
   instances Codex had tried gave the same answers and the same step counts to the digit.
3. `ours/compare.py` (never shown to Codex) checks, and exits 0 only if all hold:
   - each of the 43 instances has exactly one finished run and one answer;
   - every "yes" set is carried to itself by g and meets every one of the 273 raw lines 1 to 4 times;
   - for every instance the case log names a real line of the table, lists exactly the orbits of g that meet it,
     and case i takes orbit i and leaves out orbits 1 to i-1, so the cases cover every set that meets that line; for a
     "no", every case is marked searched to the end;
   - the answer matches ours (`../../erdos1159/order3.jsonl`).
   Output: `ours/compare.out`. Last line: 43 agree, 0 disagree, 0 not reached; 40 of 40 open types "no"; 3 of 3
   controls "yes".
4. `transcript-audit.txt`: `../../scripts/cleanroom/audit_transcript.py` over both Codex transcripts (the main one and
   its own helper). No path outside the work folder, no program outside it. Every forbidden-word hit is either the work
   folder's own name or our prompt.

## Reproduce
```
# in a COPY of run/ (it appends to results.jsonl, and compare.py wants exactly one result per instance):
python ../codex/decide.py sources/instances/inst02.txt      # appends to results.jsonl, rewrites cases/inst02.txt
# back in this folder:
python ours/compare.py run ours/key.json ../..              # needs one result per instance: clear run/results.jsonl before a full rerun
python ours/export_inst.py NEW_FOLDER NEW_KEY.json          # rebuilds the 43 instance files from this project's planes; byte-identical on 28 Dec
python codex/selftest.py                                    # run inside a folder holding results.jsonl, cases/ and sources/
```
`ours/key.json` maps the neutral names to planes and types.

## What this does and does not add
- **It is a second search, not a second proof.** `decide.py` leaves no proof that a machine can check; a "no" is the
  program reporting that its search ended. The Lean-checked proofs in `..` are still the only certificates. What this
  adds is that two programs with nothing in common but the input files reach the same 40 answers.
- **The inputs are shared.** The line tables and the maps g come from this project (`ours/export_inst.py`). This check
  says nothing about whether the tables are the named planes or the list of 40 is complete; those rest on
  `../structure3.py` and `../../erdos1159-complete/`.
- **Codex could see one hint.** The work folder was named `order3-1159-20261228`, so "1159" and "order3" were visible
  to it. With no network and no other files this gave it nothing to copy, but it was not a nameless folder.
- **Codex's own "review: SHIP"** in `codex/HANDOFF.md` is Codex checking itself, not an outside review.
- **Controls.** Three known "yes" types, and Codex's self-test of its search against brute force on 892 small made-up
  cases (`codex/selftest.py`, rerun by us: passes). No control exists for a hard "no" other than agreement with ours.
- A Claude session read `decide.py` and `METHOD.md` and found the completeness argument sound: each uncovered line
  must be met, so some orbit on it is the first one chosen, and an orbit is only ever discarded when adding it would
  put a fifth point on some line. No mathematician has reviewed it.
- A second arm, re-solving our 12,302 saved cases with the Glucose solver, was started and dropped: at about 3 to 15
  seconds a case on this laptop it would have taken 12 processor-hours or more, and this check does not depend on our
  cases at all. Before it was dropped, 55 cases of two types had been re-solved by Glucose, MiniSat or MapleSAT
  through python-sat; all came back "no solution". No output of that was kept, so it is a remark, not evidence.
