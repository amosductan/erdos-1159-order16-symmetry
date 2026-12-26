# Local handoff, 2026-12-28

The deliverables are in this folder only. There is no local Git checkout here. Nothing was committed, pushed, or deployed. The next step for Amos is to use the loop in METHOD.md for the remaining 39 instances. Run the independent checker for each YES, or use python selftest.py to audit the latest logs and witnesses.

## Reviewed snapshot

The independent read-only review returned **SHIP** with no required fixes. SHA-256 prefixes identify the local files.

| File | Prefix |
| --- | --- |
| decide.py | 53DA35F65B39940D |
| check_yes.py | 062630E0D364F741 |
| selftest.py | 342281D380EC320F |
| METHOD.md | 6BF00E45438162F8 |
| results.jsonl before further runs | D4E6F0EDD2EAEC8A |

The solver branches on the first available orbit covering an uncovered row. It uses the installed Numba compiler and fixed-size masks. A preliminary timing harness skipped parts of sampled branches. It was removed before recording results and every recorded NO was run to exhaustion with no sampling or cutoff.

| Instance | Answer | Cases searched / total | Nodes | Wall seconds |
| --- | --- | ---: | ---: | ---: |
| inst01 | YES, 32 points | 1 / 9 | 102459 | 7.484375 |
| inst02 | NO | 7 / 7 | 62749340 | 38.964630 |
| inst03 | NO | 9 / 9 | 278007425 | 84.623376 |
| inst09 | NO | 7 / 7 | 77234345 | 73.107396 |

The checker counted 160, 22, 24 and 67 lines meeting the witness in 1, 2, 3 and 4 points. The self-test matched all 892 small cases against enumeration and checked all four logs. An interrupted inst01 run was simulated after writing the log header in a separate scratch directory. Reruns regenerated the log and appended matching answers. Peak working set in that test was about 124 MiB. Only the main thread accumulated CPU time during a separate inst01 check. The reviewer independently reran inst01 and inst02 and confirmed the node counts. The review did not repeat inst03 or inst09. No full sweep, full runtime measurement or forced simultaneous-write stress test was performed. The ten processor-hour target remains unverified.
