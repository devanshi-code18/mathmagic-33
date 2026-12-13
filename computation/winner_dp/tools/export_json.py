#!/usr/bin/env python3
"""Export a DAG strategy file (results/strategies/W_K*_N*.txt) to tree JSON:
{"K","N","objective":"W","value":"p/q","tree":NODE}, NODE = {"play":[i,j],"win":NODE,"loss":NODE} | {"guess":x}
("win" = i beat j).  With --check, replays the JSON tree over all K! orders (literal model) and compares
with the value in the header.

usage: export_json.py [--check] IN.txt OUT.json
"""
import gzip
import itertools
import json
import sys
from fractions import Fraction
from math import factorial
from multiprocessing import Pool

sys.setrecursionlimit(10000)


def load(path):
    pol = {}
    K = N = None
    value = None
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
            value = t[1]
        elif t[0] in ("G", "L"):
            P = len(pairs)
            d = tuple(int(x) for x in t[2 : 2 + P])
            pol[(int(t[1]), d)] = [int(x) for x in t[2 + P :]]
    return K, N, value, pol, pairs


def build(K, N, pol, pairs):
    pidx = {p: q for q, p in enumerate(pairs)}

    def rec(n, d):
        act = pol[(n, d)]
        if n == N:
            return {"guess": act[0]}
        i, j = act
        q = pidx[(i, j)]
        dw = list(d)
        dw[q] += 1
        dl = list(d)
        dl[q] -= 1
        return {"play": [i, j], "win": rec(n + 1, tuple(dw)), "loss": rec(n + 1, tuple(dl))}

    return rec(0, tuple([0] * len(pairs)))


_T = {}


def _init(tree, K):
    _T["tree"], _T["K"] = tree, K


def _eval(orders):
    tree = _T["tree"]
    tot = 0
    for order in orders:
        rank = {v: p for p, v in enumerate(order)}
        stack = [(tree, 1)]
        while stack:
            node, w = stack.pop()
            if "guess" in node:
                if node["guess"] == order[0]:
                    tot += w
                continue
            i, j = node["play"]
            wi = 2 if rank[i] < rank[j] else 1
            stack.append((node["win"], w * wi))
            stack.append((node["loss"], w * (3 - wi)))
    return tot


def check(obj, procs=64):
    K, N = obj["K"], obj["N"]
    orders = list(itertools.permutations(range(K)))
    with Pool(procs, initializer=_init, initargs=(obj["tree"], K)) as pool:
        tot = sum(pool.map(_eval, [orders[i::procs] for i in range(procs)]))
    return Fraction(tot, factorial(K) * 3**N)


if __name__ == "__main__":
    args = sys.argv[1:]
    do_check = "--check" in args
    args = [a for a in args if a != "--check"]
    K, N, value, pol, pairs = load(args[0])
    obj = {"K": K, "N": N, "objective": "W", "value": value, "tree": build(K, N, pol, pairs)}
    with open(args[1], "w") as f:
        json.dump(obj, f, separators=(",", ":"))
    msg = f"{args[1]} K={K} N={N} value={value}"
    if do_check:
        v = check(obj)
        msg += f" replayed={v} {'OK' if v == Fraction(value) else 'MISMATCH'}"
    print(msg, flush=True)
