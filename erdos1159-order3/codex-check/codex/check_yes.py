"""Recount a JSON witness directly on the 273 original lines."""

import json
import sys
from collections import Counter
from pathlib import Path


def claim(name, argument):
    if argument is None:
        found = None
        with open('results.jsonl', encoding='utf-8') as stream:
            for line in stream:
                entry = json.loads(line)
                if entry.get('instance') == name:
                    found = entry
        if found is None:
            raise ValueError(f'no result for {name}')
    else:
        found = json.loads(argument)
    if isinstance(found, dict):
        if found.get('instance', name) != name or found.get('answer', 'YES') != 'YES':
            raise ValueError('expected a YES claim for this instance')
        found = found.get('set')
    if not isinstance(found, list) or any(type(p) is not int for p in found):
        raise ValueError('expected a JSON array of integer point numbers')
    if len(found) != len(set(found)):
        raise ValueError('duplicate point')
    return set(found)


def check(filename, points):
    with open(filename, encoding='ascii') as stream:
        if stream.readline().split() != ['273', '17']:
            raise ValueError('bad header')
        if not points <= set(range(273)):
            raise ValueError('point outside 0..272')
        histogram = Counter()
        for number in range(1, 274):
            row = [int(s) for s in stream.readline().split()]
            if len(row) != 17 or len(set(row)) != 17 or any(x < 0 or x > 272 for x in row):
                raise ValueError(f'malformed line {number}')
            hits = sum(x in points for x in row)
            if hits < 1 or hits > 4:
                raise ValueError(f'line {number} has {hits} selected points')
            histogram[hits] += 1
        permutation = [int(s) for s in stream.readline().split()]
        if sorted(permutation) != list(range(273)) or stream.read().strip():
            raise ValueError('bad permutation or trailing input')
        if {permutation[x] for x in points} != points:
            raise ValueError('g(Z) differs from Z')
        return dict(sorted(histogram.items()))


if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        raise SystemExit('usage: python check_yes.py sources/instances/instNN.txt [JSON-array-or-record]')
    source = Path(sys.argv[1])
    try:
        z = claim(source.stem, sys.argv[2] if len(sys.argv) == 3 else None)
        counts = check(source, z)
    except (ValueError, OSError, AttributeError) as error:
        raise SystemExit(f'FAIL {error}')
    print(f'OK {source.stem}  |Z|={len(z)}  lines by intersection size = {counts}')
