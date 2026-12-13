#!/usr/bin/env python3
"""Independent replay evaluator for winner-objective strategy files.

Reads a strategy (policy keyed by depth n and labelled net matrix d), replays it for every
true order of the K players with the literal game model (better player wins w.p. 2/3), and
returns the exact probability that the final guess is the best player.  It does not use
the DP, its reduction, or symmetry; it only checks that the policy is defined on every
reachable state.

usage: eval_strategy.py FILE [FILE ...]   (prints exact value and whether it matches the header)
"""
import gzip
import itertools
import sys
from fractions import Fraction
from math import factorial
from multiprocessing import Pool


def load(path):
    K = N = None
    claimed = None
    pol = {}
    pairs = None
    fh = gzip.open(path, "rt") if path.endswith(".gz") else open(path)
    for line in fh:
        if line.startswith("#"):
            continue
        t = line.split()
        if not t:
            continue
        if t[0] == "K":
            K = int(t[1])
            pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
        elif t[0] == "N":
            N = int(t[1])
        elif t[0] == "value":
            claimed = Fraction(t[1])
        elif t[0] in ("G", "L"):
            n = int(t[1])
            P = len(pairs)
            d = tuple(int(x) for x in t[2 : 2 + P])
            rest = [int(x) for x in t[2 + P :]]
            pol[(n, d)] = (t[0], rest)
    return K, N, claimed, pol, pairs


_G = {}


def _init(K, N, pol, pairs):
    _G["K"], _G["N"], _G["pol"], _G["pairs"] = K, N, pol, pairs
    _G["pidx"] = {pr: q for q, pr in enumerate(pairs)}


def _eval_orders(orders):
    """Sum over the given true orders of (3^N * P(guess correct | order))."""
    K, N, pol, pairs, pidx = _G["K"], _G["N"], _G["pol"], _G["pairs"], _G["pidx"]
    total = 0
    zero = tuple([0] * len(pairs))
    for order in orders:  # order[0] is the best player
        rank = [0] * K
        for pos, v in enumerate(order):
            rank[v] = pos
        best = order[0]
        cur = {zero: 1}
        for n in range(N):
            nxt = {}
            for d, w in cur.items():
                kind, act = pol[(n, d)]
                assert kind == "G"
                i, j = act
                q = pidx[(i, j)]
                wi = 2 if rank[i] < rank[j] else 1  # weight of "i wins"
                wj = 3 - wi
                di = list(d)
                di[q] += 1
                di = tuple(di)
                dj = list(d)
                dj[q] -= 1
                dj = tuple(dj)
                nxt[di] = nxt.get(di, 0) + w * wi
                nxt[dj] = nxt.get(dj, 0) + w * wj
            cur = nxt
        for d, w in cur.items():
            kind, act = pol[(N, d)]
            assert kind == "L"
            if act[0] == best:
                total += w
    return total


def evaluate(path, procs=32):
    K, N, claimed, pol, pairs = load(path)
    orders = list(itertools.permutations(range(K)))
    chunks = [orders[i::procs] for i in range(procs)]
    with Pool(procs, initializer=_init, initargs=(K, N, pol, pairs)) as pool:
        tot = sum(pool.map(_eval_orders, chunks))
    val = Fraction(tot, factorial(K) * 3**N)
    return K, N, val, claimed


if __name__ == "__main__":
    ok = True
    for path in sys.argv[1:]:
        K, N, val, claimed = evaluate(path)
        st = "OK" if val == claimed else "MISMATCH"
        ok &= val == claimed
        print(f"{path}\tK={K}\tN={N}\treplayed={val}\tclaimed={claimed}\t{st}", flush=True)
    sys.exit(0 if ok else 1)
