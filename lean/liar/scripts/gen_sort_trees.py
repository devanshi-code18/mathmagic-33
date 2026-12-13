#!/usr/bin/env python3
"""Untrusted search for explicit optimal noiseless trees. Lean checks its output."""
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from sys import argv

DEPTH = {2: 1, 3: 3, 4: 5, 5: 7, 6: 10, 7: 13, 8: 16}

def tree(k):
    ranks = list(permutations(range(k)))
    half = []
    for a, b in combinations(range(k), 2):
        data = bytearray((len(ranks)+7)//8)
        for j, o in enumerate(ranks):
            if o[a] < o[b]:
                data[j//8] |= 1 << (j%8)
        half.append((33 + 1 + a*k + b, int.from_bytes(data, 'little')))

    @lru_cache(maxsize=250_000)
    def solve(c, d):
        n = c.bit_count()
        if n <= 1:
            return (33,)
        if n > (1 << d):
            return None
        choices = []
        for code, m in half:
            yes = c & m
            no = c ^ yes
            if yes and no and max(yes.bit_count(), no.bit_count()) <= (1 << (d-1)):
                choices.append((max(yes.bit_count(), no.bit_count()), code, yes, no))
        for _, code, yes, no in sorted(choices):
            y = solve(yes, d-1)
            if y is not None:
                z = solve(no, d-1)
                if z is not None:
                    return (code, y, z)
        return None

    def emit(node, out):
        out.append(node[0])
        if len(node) == 3:
            emit(node[1], out)
            emit(node[2], out)

    root = solve((1 << len(ranks))-1, DEPTH[k])
    assert root is not None
    data = bytearray()
    emit(root, data)
    return data

if __name__ == '__main__':
    root = Path(__file__).resolve().parent.parent / 'MM33LC' / 'trees'
    root.mkdir(exist_ok=True)
    for k in (map(int, argv[1:]) if len(argv) > 1 else range(2, 9)):
        data = tree(k)
        (root / f'S{k}.tree').write_bytes(data)
        print(f'{k}: {len(data)} nodes, depth <= {DEPTH[k]}', flush=True)
