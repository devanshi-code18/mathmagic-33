"""Exact replay of a DAG policy keyed by (games played, net matrix d) -- M3's text format:
  'G n d_01 d_02 ... i j'  after n games with net matrix d, play i vs j (i wins -> d_ij + 1)
  'L N d_01 ... x'         after all N games guess player x (W)  [or a full order for R]
For each true order s, the exact probability of reaching each (n, d) is propagated (integer
numerators over 3^n; every history with the same (n, d) takes the same later actions under
such a policy), then the guesses are scored.  Independent of the solvers' value functions.
usage: python3 dagreplay.py FILE [--obj W]
"""
import itertools
import json
import math
import sys
from fractions import Fraction

import numpy as np


def main():
    path = sys.argv[1]
    obj = "W"
    if "--obj" in sys.argv:
        obj = sys.argv[sys.argv.index("--obj") + 1]
    K = N = None
    claim = None
    pol = {}
    with open(path) as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            p = line.split()
            if p[0] == "K":
                K = int(p[1])
            elif p[0] == "N":
                N = int(p[1])
            elif p[0] == "value":
                claim = p[1]
            elif p[0] in ("G", "L"):
                nd = K * (K - 1) // 2
                n = int(p[1])
                d = tuple(int(x) for x in p[2:2 + nd])
                rest = [int(x) for x in p[2 + nd:]]
                pol[(n, d)] = (p[0], rest)
    pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
    pidx = {pr: k for k, pr in enumerate(pairs)}
    orders = list(itertools.permutations(range(K)))
    nO = len(orders)
    pos = np.array([[s.index(x) for x in range(K)] for s in orders], dtype=np.int64)
    top = np.array([s[0] for s in orders])
    oindex = {s: k for k, s in enumerate(orders)}
    big = 3 ** N >= 2 ** 62
    dt = object if big else np.int64
    layer = {tuple([0] * len(pairs)): np.ones(nO, dtype=dt)}
    missing = 0
    for n in range(N):
        nxt = {}
        for d, vec in layer.items():
            act = pol.get((n, d))
            if act is None or act[0] != "G":
                raise SystemExit(f"policy has no game for state n={n} d={d}")
            i, j = act[1][:2]
            m = pos[:, i] < pos[:, j]  # True: i above j -> P(i wins) = 2/3
            wi = np.where(m, 2, 1).astype(dt)
            wj = np.where(m, 1, 2).astype(dt)
            a, b = (i, j) if i < j else (j, i)
            k = pidx[(a, b)]
            sgn = 1 if i < j else -1
            for delta, w in ((sgn, wi), (-sgn, wj)):
                d2 = list(d)
                d2[k] += delta
                d2 = tuple(d2)
                v = vec * w
                if d2 in nxt:
                    nxt[d2] = nxt[d2] + v
                else:
                    nxt[d2] = v
        layer = nxt
    total = 0
    for d, vec in layer.items():
        act = pol.get((N, d))
        if act is None or act[0] != "L":
            raise SystemExit(f"policy has no guess for leaf d={d}")
        if obj == "W":
            total += int(vec[top == act[1][0]].sum())
        else:
            total += int(vec[oindex[tuple(act[1][:K])]])
    val = Fraction(total, math.factorial(K) * 3 ** N)
    print(json.dumps({"file": path, "K": K, "N": N, "value": f"{val.numerator}/{val.denominator}",
                      "claim": claim, "match": claim == f"{val.numerator}/{val.denominator}",
                      "leaf_states": len(layer)}))


if __name__ == "__main__":
    main()
