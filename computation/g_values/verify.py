#!/usr/bin/env python3
"""Independent checker for gsearch certificates (no search, no canonical forms).

Positive certificate (*.pos) proves f(antichain_K) >= T:
  P id t poset a b c1 perm1 c2 perm2
  claim f(poset) >= t (t >= 2): a,b incomparable; child a<b (resp. b<a), relabelled by perm
  (perm[i] = new label of old element i), equals poset of entry c with t_c >= t-1;
  c = -1 allowed only when t-1 <= 1 (t-1 == 1: child must be non-total).
Negative certificate (*.neg) proves f(antichain_K) < T:
  E id t poset            claim f < t because e(poset) < 2^t
  N id t poset items      claim f < t; one item per incomparable pair a<b (labels):
     a:b:C                min(e(P+a<b), e(P+b<a)) < 2^(t-1)
     a:b:d:c:perm         child (d=0: a<b, d=1: b<a) relabelled = poset of entry c, whose claim t_c <= t-1
Poset = comma-separated hex masks up[i] (bit j set iff i < j).
f(P) >= t iff t == 0 or some incomparable a,b has f(P+a<b) >= t-1 and f(P+b<a) >= t-1;
a non-redundant strategy can only end at a total order, and f(total) = 0.
"""
import sys
from functools import lru_cache


def parse_poset(s, n):
    up = [int(x, 16) for x in s.split(',')]
    assert len(up) == n
    return tuple(up)


def check_order(up, n):
    for i in range(n):
        assert not (up[i] >> i) & 1, "reflexive"
        for j in range(n):
            if (up[i] >> j) & 1:
                assert up[j] & ~up[i] == 0, "not transitive"


def closure_add(up, n, a, b):
    """Transitive closure of relation up + (a<b), by Warshall on rows."""
    rows = list(up)
    rows[a] |= 1 << b
    for k in range(n):
        bk = 1 << k
        rk = rows[k]
        for i in range(n):
            if rows[i] & bk:
                rows[i] |= rk
    for i in range(n):
        assert not (rows[i] >> i) & 1, "cycle"
    return tuple(rows)


def comparable(up, a, b):
    return (up[a] >> b) & 1 or (up[b] >> a) & 1


def is_total(up, n):
    for a in range(n):
        for b in range(a + 1, n):
            if not comparable(up, a, b):
                return False
    return True


def relabel_equal(child, perm, target, n):
    for i in range(n):
        m = 0
        for j in range(n):
            if (child[i] >> j) & 1:
                m |= 1 << perm[j]
        if m != target[perm[i]]:
            return False
    return True


def count_ext(up, n):
    """Number of linear extensions: remove minimal elements, memo on the remaining set."""
    below = [0] * n
    for i in range(n):
        for j in range(n):
            if (up[i] >> j) & 1:
                below[j] |= 1 << i

    @lru_cache(maxsize=None)
    def cnt(rem):
        if rem == 0:
            return 1
        tot = 0
        r = rem
        while r:
            x = (r & -r).bit_length() - 1
            r &= r - 1
            if below[x] & rem == 0:
                tot += cnt(rem & ~(1 << x))
        return tot

    return cnt((1 << n) - 1)


def parse_perm(s, n):
    p = [int(ch, 32) for ch in s]
    assert len(p) == n and sorted(p) == list(range(n))
    return p


def verify(path):
    with open(path) as f:
        head = f.readline().split()
        assert head[0] == 'K' and head[2] == 'ROOT' and head[4] == 'T'
        n = int(head[1]); T = int(head[5])
        ents = {}
        for line in f:
            w = line.split()
            if not w:
                continue
            ents[int(w[1])] = w
    root = ents[0]
    up0 = parse_poset(root[3], n)
    assert all(x == 0 for x in up0), "root is not the antichain"
    assert int(root[2]) == T
    kind = root[0]
    posets = {}
    for i, w in ents.items():
        posets[i] = parse_poset(w[3], n)
        check_order(posets[i], n)
    if kind == 'P':
        for i, w in ents.items():
            assert w[0] == 'P'
            t = int(w[2]); up = posets[i]
            assert t >= 2
            a, b = int(w[4]), int(w[5])
            assert a != b and not comparable(up, a, b), "redundant comparison"
            for k, (x, y) in enumerate(((a, b), (b, a))):
                c = int(w[6 + 2 * k]); ps = w[7 + 2 * k]
                child = closure_add(up, n, x, y)
                if t - 1 == 0:
                    continue
                if t - 1 == 1:
                    assert not is_total(child, n)
                    continue
                assert c >= 0
                tc = int(ents[c][2])
                assert tc >= t - 1
                assert relabel_equal(child, parse_perm(ps, n), posets[c], n), "relabel mismatch"
        print(f"{path}: OK  f(antichain_{n}) >= {T}  ({len(ents)} entries)")
        return ('>=', n, T)
    else:
        for i, w in ents.items():
            t = int(w[2]); up = posets[i]
            if w[0] == 'E':
                assert count_ext(up, n) < (1 << t)
                continue
            assert w[0] == 'N' and t >= 1
            need = 1 << (t - 1)
            seen = set()
            e = None
            for item in w[4:]:
                parts = item.split(':')
                a, b = int(parts[0]), int(parts[1])
                assert a < b and not comparable(up, a, b)
                assert (a, b) not in seen
                seen.add((a, b))
                if parts[2] == 'C':
                    if e is None:
                        e = count_ext(up, n)
                    e1 = count_ext(closure_add(up, n, a, b), n)
                    assert min(e1, e - e1) < need, "count refutation fails"
                else:
                    d = int(parts[2]); c = int(parts[3]); ps = parts[4]
                    child = closure_add(up, n, a, b) if d == 0 else closure_add(up, n, b, a)
                    tc = int(ents[c][2])
                    assert tc <= t - 1
                    assert relabel_equal(child, parse_perm(ps, n), posets[c], n), "relabel mismatch"
            allpairs = {(a, b) for a in range(n) for b in range(a + 1, n) if not comparable(up, a, b)}
            assert seen == allpairs, "missing pairs"
        print(f"{path}: OK  f(antichain_{n}) < {T}  ({len(ents)} entries)")
        return ('<', n, T)


if __name__ == '__main__':
    for p in sys.argv[1:]:
        verify(p)
