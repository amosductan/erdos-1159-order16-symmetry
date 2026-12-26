"""Decide one order-16 instance by exhaustive search over point orbits."""

import os
import sys
import time
import json
from pathlib import Path

START = time.perf_counter()
for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS',
            'NUMBA_NUM_THREADS', 'BLIS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
from numba import njit, types
from numba.extending import intrinsic


def read_instance(path):
    (n, k), *lines, g = [list(map(int, row.split()))
                        for row in path.read_text(encoding='ascii').splitlines()]
    if ((n, k) != (273, 17) or len(lines) != n or len(g) != n
            or sorted(g) != list(range(n)) or any(g[g[g[p]]] != p for p in range(n))
            or any(len(line) != k or len(set(line)) != k
                   or min(line) < 0 or max(line) >= n for line in lines)):
        raise ValueError('invalid plane dimensions, point IDs or order-three map')

    orbits = sorted({tuple(sorted({i, g[i], g[g[i]]})) for i in range(n)},
                    key=lambda o: (len(o), o))
    index = {p: j for j, orbit in enumerate(orbits) for p in orbit}
    # Repetitions encode the actual weight, also on lines fixed by g.
    originals = {}
    for i, line in enumerate(lines):
        originals.setdefault(tuple(sorted(index[p] for p in line)), i)
    rows = sorted(originals, key=lambda row: (len(set(row)), row))
    if max(len(rows), len(orbits)) > 128:
        raise ValueError('two-word masks require at most 128 orbits and 128 distinct rows')
    return lines, orbits, rows, originals[rows[0]]


def pack(rows, ncols):
    # For thresholds 1,2,3, store low and high words in adjacent slots.
    cols = np.zeros((ncols, 6), dtype=np.uint64)
    masks = np.zeros((128, 6), dtype=np.uint64)
    for i, row in enumerate(rows):
        for j in set(row):
            for w in range(row.count(j)):
                cols[j, 2*w + i//64] |= np.uint64(1 << (i % 64))
                masks[i, 2*w + j//64] |= np.uint64(1 << (j % 64))
    # Rows with any weight >=2 and >=3, respectively.
    special = np.bitwise_or.reduce(cols[:, 2:], axis=0)
    return cols, masks, special


# Make the two unsigned 64-bit operations available to Numba.
@intrinsic
def low_index(typingctx, x):
    assert x == types.uint64

    def codegen(context, builder, signature, args):
        return builder.cttz(args[0], context.get_constant(types.boolean, False))
    return types.uint64(x), codegen


@intrinsic
def count(typingctx, x):
    assert x == types.uint64

    def codegen(context, builder, signature, args):
        return builder.ctpop(args[0])
    return types.uint64(x), codegen


ONE = np.uint64(1)


@njit(inline='always')
def bans(x, off, masks, slot):
    """Union of the specified candidate masks for rows in this word."""
    lo = hi = np.uint64(0)
    while x:
        i = np.int64(low_index(x)) + off
        lo |= masks[i, slot]
        hi |= masks[i, slot+1]
        x &= x - ONE
    return lo, hi


@njit(inline='always')
def advance(u, v, w, j, cols, masks, h, special):
    """Add orbit j in row word h. u = zero, v = >=2, w = >=3."""
    m = cols[j, h]
    d = cols[j, h+2]
    t = cols[j, h+4]
    # Touched rows now at least 4, 3, 2, respectively.
    x = (w & m) | (v & d) | (~u & t)
    y = (v & m) | (~u & d) | t
    z = (~u & m) | d
    l1, r1 = bans(x, 64*h, masks, 0)
    l2, r2 = bans(y & special[h], 64*h, masks, 2)
    l3, r3 = bans(z & special[h+2], 64*h, masks, 4)
    return u & ~m, v | z, w | y, l1 | l2 | l3, r1 | r2 | r3


@njit(inline='always')
def pick(x, off, masks, lo, hi, best, row):
    """Find an uncovered row with fewest available candidates."""
    while x:
        i = np.int64(low_index(x)) + off
        size = np.int64(count(masks[i, 0] & lo) + count(masks[i, 1] & hi))
        if size < best:
            best, row = size, i
            if size == 0:
                break
        x &= x - ONE
    return best, row


@njit
def search(cols, masks, special, stack, path):
    """Search one case. Return (witness length or zero, orbit additions tried)."""
    # Ten words per frame, in pairs: u, v, w, available, remaining siblings.
    depth = 0
    nodes = 0
    while depth >= 0:
        left = stack[depth, 8]
        right = stack[depth, 9]
        # Remove j from the parent as well, so later siblings exclude it.
        if left:
            j = np.int64(low_index(left))
            bit = left & (-left)
            stack[depth, 8] = left ^ bit
            stack[depth, 6] &= ~bit
        elif right:
            j = 64 + np.int64(low_index(right))
            bit = right & (-right)
            stack[depth, 9] = right ^ bit
            stack[depth, 7] &= ~bit
        else:
            depth -= 1
            continue

        nodes += 1
        path[depth] = j
        u0, v0, w0, l0, r0 = advance(stack[depth, 0], stack[depth, 2], stack[depth, 4],
                                     j, cols, masks, 0, special)
        u1, v1, w1, l1, r1 = advance(stack[depth, 1], stack[depth, 3], stack[depth, 5],
                                     j, cols, masks, 1, special)
        if not (u0 | u1):
            return depth+1, nodes

        lo = stack[depth, 6] & ~(l0 | l1)
        hi = stack[depth, 7] & ~(r0 | r1)
        best, row = pick(u0, 0, masks, lo, hi, 18, -1)
        if best == 0:
            continue
        best, row = pick(u1, 64, masks, lo, hi, best, row)
        if best == 0:
            continue

        depth += 1
        stack[depth, 0] = u0
        stack[depth, 1] = u1
        stack[depth, 2] = v0
        stack[depth, 3] = v1
        stack[depth, 4] = w0
        stack[depth, 5] = w1
        stack[depth, 6] = lo
        stack[depth, 7] = hi
        stack[depth, 8] = lo & masks[row, 0]
        stack[depth, 9] = hi & masks[row, 1]
    return 0, nodes


def words(bits):
    return [bits & ((1 << 64) - 1), bits >> 64]


def run_case(packed, nrows, available, first):
    stack = np.zeros((129, 10), dtype=np.uint64)
    path = np.empty(128, dtype=np.int64)
    stack[0, :2] = words((1 << nrows) - 1)
    stack[0, 6:8] = words(available)
    stack[0, 8:] = words(1 << first)
    length, nodes = search(*packed, stack, path)
    return path[:length].tolist(), nodes


def decide(path, log):
    lines, orbits, rows, line_index = read_instance(path)
    packed = pack(rows, len(orbits))
    candidates = sorted(set(rows[0]))
    result = dict(instance=path.stem, answer='NO', cases=len(candidates),
                  searched=0, nodes=0, orbits=len(orbits), rows=len(rows))
    print(json.dumps(dict(instance=path.stem, line_index=line_index,
                          line=lines[line_index], ordered_orbits=[orbits[j] for j in candidates])),
          file=log, flush=True)
    available = (1 << len(orbits)) - 1
    for i, first in enumerate(candidates):
        case = dict(case=i+1, include=orbits[first], exclude=[orbits[j] for j in candidates[:i]])
        if result['answer'] == 'YES':
            case.update(status='SKIPPED_AFTER_YES', nodes=0)
        else:
            start = time.perf_counter()
            chosen, nodes = run_case(packed, len(rows), available, first)
            result['searched'] += 1
            result['nodes'] += nodes
            case.update(nodes=nodes, seconds=round(time.perf_counter()-start, 6))
            if chosen:
                z = sorted(p for j in chosen for p in orbits[j])
                if len(z) != len(set(z)) or any(not 1 <= len(set(z).intersection(line)) <= 4
                                                for line in lines):
                    raise RuntimeError('invalid search witness')
                result.update(answer='YES', set=z)
                case.update(status='WITNESS', set=z)
            else:
                case.update(status='EXHAUSTED')
        print(json.dumps(case), file=log, flush=True)
        available &= ~(1 << first)
    return result


def append_result(result):
    # Serialize writers, including on Windows where append alone can race.
    data = (json.dumps(result) + '\n').encode('ascii')
    with open('results.jsonl', 'a+b', buffering=0) as out:
        out.seek(0)
        if os.name == 'nt':
            import msvcrt
            msvcrt.locking(out.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(out, fcntl.LOCK_EX)
        out.seek(0, os.SEEK_END)
        if out.write(data) != len(data):
            raise OSError('short results write')
        # Closing releases the lock.


def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: python decide.py sources/instances/instNN.txt')
    path = Path(sys.argv[1])
    dest = Path('cases') / (path.stem + '.txt')
    dest.parent.mkdir(exist_ok=True)
    tmp = dest.with_suffix('.tmp')
    with tmp.open('w', encoding='ascii') as log:
        result = decide(path, log)
    tmp.replace(dest)
    result['seconds'] = round(time.perf_counter()-START, 6)
    append_result(result)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
