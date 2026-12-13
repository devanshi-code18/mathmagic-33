"""Naive reference: full game-tree search, no memo, no symmetry, exact Fractions,
probabilities multiplied game by game per true order. Only for tiny K, N."""
import itertools
import sys
from fractions import Fraction

P_WIN, P_LOSE = Fraction(2, 3), Fraction(1, 3)


def brute(K, N, obj):
    orders = list(itertools.permutations(range(K)))
    pos = [{x: k for k, x in enumerate(s)} for s in orders]
    pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]
    nO = len(orders)

    def rec(lik, r):
        # lik[k] = P(history | order k)
        if r == 0:
            if obj == "R":
                return max(lik) / nO
            return max(sum(lik[k] for k in range(nO) if orders[k][0] == x) for x in range(K)) / nO
        best = Fraction(0)
        for (i, j) in pairs:
            w = [lik[k] * (P_WIN if pos[k][i] < pos[k][j] else P_LOSE) for k in range(nO)]
            l = [lik[k] * (P_LOSE if pos[k][i] < pos[k][j] else P_WIN) for k in range(nO)]
            v = rec(w, r - 1) + rec(l, r - 1)
            if v > best:
                best = v
        return best

    return rec([Fraction(1)] * nO, N)


if __name__ == "__main__":
    obj = sys.argv[1]
    for spec in sys.argv[2:]:
        K, N = map(int, spec.split(","))
        print(obj, K, N, brute(K, N, obj), flush=True)
