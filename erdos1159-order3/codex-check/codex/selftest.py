"""Optional small exhaustive comparisons and audit of the current result logs."""
import itertools
import json
import random
from collections import Counter
from pathlib import Path

import decide
import check_yes


def test_kernel():
    rng = random.Random(304)
    counts = Counter()
    for _ in range(300):
        n = rng.randint(3, 10)
        # Leave gaps to exercise the top bit and both sides of a word boundary.
        ids = sorted(rng.sample([0, 1, 5, 31, 62, 63, 64, 65, 90, 100, 126, 127], n))
        rows = []
        for i in range(rng.choice([3, 6, 10, 20, 63, 64, 65, 100, 128])):
            support = rng.sample(ids, rng.randint(1, min(n, 5)))
            rows.append(tuple(j for j in support for _ in range(rng.randint(1, 3))))
        packed = decide.pack(rows, 128)
        available = sum(1 << j for j in ids)
        for first in sorted(set(rows[0])):
            def valid(chosen):
                return all(1 <= sum(j in chosen for j in row) <= 4 for row in rows)

            rest = [j for j in ids if j != first and (available >> j) & 1]
            expected = any(valid({first, *subset}) for k in range(len(rest)+1)
                           for subset in itertools.combinations(rest, k))
            path, nodes = decide.run_case(packed, len(rows), available, first)
            assert nodes > 0 and bool(path) == expected
            if path:
                assert path[0] == first and len(path) == len(set(path))
                assert all((available >> j) & 1 for j in path) and valid(set(path))
            counts[expected] += 1
            available ^= 1 << first
    assert counts[True] and counts[False]
    print('Kernel cases compared with subset enumeration', counts)


def audit(record):
    name = record['instance']
    source = Path('sources/instances') / (name + '.txt')
    _, *lines, g = [list(map(int, row.split())) for row in source.read_text().splitlines()]
    log = Path('cases') / (name + '.txt')
    header, *cases = map(json.loads, log.read_text().splitlines())
    line = lines[header['line_index']]
    assert header['line'] == line and header['instance'] == name
    required = {frozenset((x, g[x], g[g[x]])) for x in line}
    order = header['ordered_orbits']
    assert len(order) == len(required) == len(cases) == record['cases']
    assert {frozenset(group) for group in order} == required
    assert sum(c['nodes'] for c in cases) == record['nodes']
    witness = None
    searched = 0
    for index, c in enumerate(cases):
        assert c['case'] == index+1 and c['include'] == order[index] and c['exclude'] == order[:index]
        if witness is not None:
            assert c['status'] == 'SKIPPED_AFTER_YES' and c['nodes'] == 0
            continue
        searched += 1
        assert c['nodes'] > 0
        if c['status'] == 'WITNESS':
            witness = set(c['set'])
            assert set(c['include']) <= witness and not any(witness.intersection(o) for o in c['exclude'])
            assert c['set'] == record['set']
            check_yes.check(source, witness)
        else:
            assert c['status'] == 'EXHAUSTED'
    assert searched == record['searched']
    assert record['answer'] == ('NO' if witness is None else 'YES')
    print('Case coverage OK', name)


if __name__ == '__main__':
    test_kernel()
    results = Path('results.jsonl')
    if results.exists():
        latest = {r['instance']: r for r in map(json.loads, results.read_text().splitlines())}
        for result in latest.values():
            audit(result)
