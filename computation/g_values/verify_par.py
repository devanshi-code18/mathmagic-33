#!/usr/bin/env python3
"""Parallel driver for verify.py semantics on large certificates.
Same checks as verify.py (imports its functions); posets kept in a flat array; workers verify
disjoint line ranges. usage: verify_par.py cert nworkers"""
import sys, os
from array import array
from multiprocessing import Pool
import verify as V

PATH = None; N = None; T = None; KIND = None; FLAT = None; TV = None; NENT = None


def load(path):
    global PATH, N, T, KIND, FLAT, TV, NENT
    PATH = path
    with open(path) as f:
        head = f.readline().split()
        N = int(head[1]); T = int(head[5])
        flat = array('I'); tv = bytearray(); ids = []
        for line in f:
            w = line.split(None, 4)
            if not w:
                continue
            i = int(w[1])
            assert i == len(ids), "ids must be dense and in order"
            ids.append(i)
            if i == 0:
                KIND = w[0]
            tv.append(int(w[2]))
            up = V.parse_poset(w[3], N)
            flat.extend(up)
    FLAT = flat; TV = tv; NENT = len(tv)


def poset(i):
    return tuple(FLAT[i * N:(i + 1) * N])


def work(rng):
    lo, hi = rng
    n = N
    cnt = 0
    with open(PATH) as f:
        f.readline()
        for idx, line in enumerate(f):
            if idx < lo:
                continue
            if idx >= hi:
                break
            w = line.split()
            i = int(w[1]); t = int(w[2]); up = poset(i)
            V.check_order(up, n)
            if KIND == 'P':
                assert w[0] == 'P' and t >= 2
                a, b = int(w[4]), int(w[5])
                assert a != b and not V.comparable(up, a, b)
                for k, (x, y) in enumerate(((a, b), (b, a))):
                    c = int(w[6 + 2 * k]); ps = w[7 + 2 * k]
                    child = V.closure_add(up, n, x, y)
                    if t - 1 == 0:
                        continue
                    if t - 1 == 1:
                        assert not V.is_total(child, n); continue
                    assert c >= 0 and TV[c] >= t - 1
                    assert V.relabel_equal(child, V.parse_perm(ps, n), poset(c), n)
            else:
                if w[0] == 'E':
                    assert V.count_ext(up, n) < (1 << t); cnt += 1; continue
                assert w[0] == 'N' and t >= 1
                need = 1 << (t - 1); seen = set(); e = None
                for item in w[4:]:
                    parts = item.split(':')
                    a, b = int(parts[0]), int(parts[1])
                    assert a < b and not V.comparable(up, a, b) and (a, b) not in seen
                    seen.add((a, b))
                    if parts[2] == 'C':
                        if e is None:
                            e = V.count_ext(up, n)
                        e1 = V.count_ext(V.closure_add(up, n, a, b), n)
                        assert min(e1, e - e1) < need
                    else:
                        d = int(parts[2]); c = int(parts[3]); ps = parts[4]
                        child = V.closure_add(up, n, a, b) if d == 0 else V.closure_add(up, n, b, a)
                        assert TV[c] <= t - 1
                        assert V.relabel_equal(child, V.parse_perm(ps, n), poset(c), n)
                allpairs = {(a, b) for a in range(n) for b in range(a + 1, n) if not V.comparable(up, a, b)}
                assert seen == allpairs
            cnt += 1
    return cnt


if __name__ == '__main__':
    path = sys.argv[1]; nw = int(sys.argv[2])
    load(path)
    assert all(x == 0 for x in poset(0)) and TV[0] == T
    step = (NENT + nw * 8 - 1) // (nw * 8)
    ranges = [(lo, min(NENT, lo + step)) for lo in range(0, NENT, step)]
    with Pool(nw) as pool:
        total = sum(pool.map(work, ranges, chunksize=1))
    assert total == NENT
    rel = '>=' if KIND == 'P' else '<'
    print(f"{path}: OK  f(antichain_{N}) {rel} {T}  ({NENT} entries, python, {nw} workers)")
