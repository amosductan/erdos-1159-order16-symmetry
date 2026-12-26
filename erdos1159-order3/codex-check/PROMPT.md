# Task: decide 43 finite search problems, with your own program

Work only inside this folder. Do not read any file outside it, do not use the network, and do not look for other
people's code or results on this problem. Anything you write or run must stay under 4 GiB of memory.

## The problem
`sources/instances/inst01.txt` to `inst43.txt` each hold one instance:

- line 1: `273 17`
- next 273 lines: one line of a finite projective plane of order 16 per row, as 17 point numbers (points are 0..272)
- last row: 273 numbers, a map g on the points (point p goes to the p-th number). g carries lines to lines and
  g applied three times is the identity.

For each instance, decide this question:

> Is there a set Z of points with g(Z) = Z such that every one of the 273 lines contains at least 1 and at most 4
> points of Z?

The answer for each instance is either a set (YES, with the set) or a complete proof by exhaustive search that there
is none (NO). An answer of NO must come from a search that covers every possibility; a search that only failed to
find a set is not an answer. Some instances may be YES and some NO; you are not told which.

## What to deliver
1. `decide.py`: `python decide.py sources/instances/instNN.txt` decides one instance and appends one JSON line to
   `results.jsonl`: `{"instance": "instNN", "answer": "YES" | "NO", "set": [...] (for YES), "seconds": ..., plus any
   counts that describe the search, such as the number of cases}`. One process, one thread, per instance, so that
   several instances can be run side by side. If it is interrupted it may simply be rerun. It must also write, per
   instance, a file `cases/instNN.txt` that lists every case the search was split into and how each was closed, so
   that someone else can check that the cases cover everything.
2. `check_yes.py`: recounts a claimed set against the raw file (g(Z) = Z, every line 1 to 4), sharing no code with
   `decide.py`.
3. `METHOD.md`: the method, and the argument for why a NO from it is complete (why the cases cover every
   possible set, and why each rule that discards cases is sound).

## Constraints on method
- The method is yours to choose. One fact to save you time: asking a SAT solver the whole question for one instance
  in a single call has been seen not to finish in hours on some of these, so expect to need to split into cases.
- `python` here is Python 3.11 with numpy and python-sat (`pysat`) installed. Do not use any version of CaDiCaL:
  the answers will be compared with a CaDiCaL-based run, and a different solver is the point. Any other solver in
  pysat is fine, and so is a search you write yourself. Nothing can be installed.
- Aim for a total of at most about 10 processor-hours over the 43 instances; faster is better.

## How much to run
Do not run all 43. Test `decide.py` on a few instances of your choosing until you are confident it is correct and
resumable, spending at most about 40 minutes of running time in total, at most 3 processes at once (the machine is
busy). I will run the full set afterwards. Say in your last message which instances you ran, what they returned
and how long they took, and anything about the program I need to know to run the rest.
