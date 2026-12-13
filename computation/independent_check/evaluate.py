"""Exact evaluator for an adaptive tournament strategy file.

Independent of the DP code: for every true order s it propagates the exact
probability of reaching each node (integer numerators over 3^depth) and adds
the probability that the leaf's guess is correct under s.

Strategy file (JSON):
  {"K": 4, "N": 6, "objective": "R" | "W",
   "tree": NODE}                     -- or "policy": {HISTORY: ACTION, ...}
  NODE   := {"play": [i, j], "win": NODE, "loss": NODE}   win = i beat j
          | {"guess": [o_0, ..., o_{K-1}]}  (R: full order, best first)
          | {"guess": x}                     (W: predicted best player)
          | {} or null                       (use the Bayes-optimal guess)
  HISTORY:= "" for the root, else games in order separated by spaces,
            each "w>l" (winner>loser), e.g. "0>1 2>0".
  ACTION := [i, j] | {"play": [i, j]} | {"guess": ...} | {}
Players are 0..K-1 or letters A, B, C, ...  "N" (optional) is checked: every
leaf must sit at depth N (pass --allow-short to accept shorter branches;
a shorter branch is valid since extra games never hurt only if padded, so
the reported value is then for "at most N" games).

usage: python3 evaluate.py STRATEGY.json [--allow-short] [--quiet]
prints JSON: value (exact fraction), decimal, leaves, depth range.
"""
import itertools
import json
import math
import sys
from fractions import Fraction

import numpy as np


def _pl(x, K):
    if isinstance(x, str):
        x = x.strip()
        v = int(x) if x.isdigit() else ord(x.upper()) - ord("A")
    else:
        v = int(x)
    if not 0 <= v < K:
        raise ValueError(f"player {x!r} out of range for K={K}")
    return v


def policy_to_tree(policy, K):
    def key_of(games):
        return " ".join(f"{w}>{l}" for (w, l) in games)

    # normalise keys: accept letters or digits, canonical form uses digits
    norm = {}
    for k, v in policy.items():
        games = []
        for tok in k.split():
            w, l = tok.split(">")
            games.append((_pl(w, K), _pl(l, K)))
        norm[key_of(games)] = v

    def build(games):
        act = norm.get(key_of(games))
        if act is None:
            return {}
        if isinstance(act, list):
            act = {"play": act}
        if "play" in act:
            i, j = (_pl(x, K) for x in act["play"])
            return {"play": [i, j], "win": build(games + [(i, j)]), "loss": build(games + [(j, i)])}
        return act

    return build([])


def evaluate(strat, allow_short=False):
    K = int(strat["K"])
    obj = strat["objective"].upper()[0]
    Nreq = strat.get("N")
    tree = strat["tree"] if "tree" in strat else policy_to_tree(strat["policy"], K)
    orders = list(itertools.permutations(range(K)))
    nO = len(orders)
    pos = np.array([[s.index(x) for x in range(K)] for s in orders], dtype=np.int64)
    top = np.array([s[0] for s in orders])
    order_index = {s: k for k, s in enumerate(orders)}
    leaves = []  # (depth, numerator over 3^depth)
    stats = {"leaves": 0, "bayes_guesses": 0, "mind": 10 ** 9, "maxd": 0}

    def leaf(node, vec, depth):
        g = None if not node else node.get("guess")
        if g is None:
            stats["bayes_guesses"] += 1
            if obj == "R":
                num = int(vec.max())
            else:
                num = max(int(vec[top == x].sum()) for x in range(K))
        elif obj == "R":
            o = tuple(_pl(x, K) for x in g)
            if sorted(o) != list(range(K)):
                raise ValueError(f"bad order guess {g}")
            num = int(vec[order_index[o]])
        else:
            if isinstance(g, list):
                g = g[0]
            num = int(vec[top == _pl(g, K)].sum())
        leaves.append((depth, num))
        stats["leaves"] += 1
        stats["mind"] = min(stats["mind"], depth)
        stats["maxd"] = max(stats["maxd"], depth)

    stack = [(tree, np.ones(nO, dtype=np.int64), 0)]
    while stack:
        node, vec, depth = stack.pop()
        if node and "play" in node:
            i, j = (_pl(x, K) for x in node["play"])
            if i == j:
                raise ValueError("player plays itself")
            m = pos[:, i] < pos[:, j]
            w = np.where(m, 2, 1)
            l = np.where(m, 1, 2)
            if "win" not in node or "loss" not in node:
                raise ValueError(f"node missing a branch at depth {depth}")
            stack.append((node["win"], vec * w, depth + 1))
            stack.append((node["loss"], vec * l, depth + 1))
        else:
            leaf(node, vec, depth)
    D = stats["maxd"]
    if Nreq is not None and not allow_short:
        if stats["mind"] != Nreq or D != Nreq:
            raise ValueError(f"leaf depths {stats['mind']}..{D} != N={Nreq}")
    total = sum(num * 3 ** (D - d) for d, num in leaves)
    val = Fraction(total, math.factorial(K) * 3 ** D)
    return val, stats


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    with open(args[0]) as f:
        strat = json.load(f)
    val, st = evaluate(strat, allow_short="--allow-short" in sys.argv)
    print(json.dumps({"file": args[0], "K": strat["K"], "objective": strat["objective"], "N": strat.get("N"),
                      "value": f"{val.numerator}/{val.denominator}", "decimal": f"{float(val):.12f}",
                      "leaves": st["leaves"], "depth": [st["mind"], st["maxd"]],
                      "bayes_guesses_filled": st["bayes_guesses"]}))
