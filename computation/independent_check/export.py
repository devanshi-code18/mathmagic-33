"""Export an optimal adaptive strategy (decision tree) from the exact DP.
usage: python3 export.py R 4 7 out.json [--letters]
Ties between pairs: the first pair in (0,1),(0,2),...,(K-2,K-1) order."""
import json
import sys

from core import Game


def export(obj, K, N, letters=False):
    g = Game(K, obj)
    lab = (lambda x: chr(ord("A") + x)) if letters else (lambda x: x)

    def node(c, r):
        if r == 0:
            gs = g.best_guess(c)
            return {"guess": [lab(x) for x in gs] if obj == "R" else lab(gs)}
        vals = g.pair_values(c, r)
        b = max(range(len(vals)), key=lambda p: (vals[p], -p))
        i, j = g.pairs[b]
        cl = list(c)
        cl[i * K + j] += 1
        win = node(tuple(cl), r - 1)
        cl[i * K + j] -= 1
        cl[j * K + i] += 1
        loss = node(tuple(cl), r - 1)
        return {"play": [lab(i), lab(j)], "win": win, "loss": loss}

    num, fr = g.solve(N)
    tree = node(tuple([0] * (K * K)), N)
    return {"K": K, "N": N, "objective": obj, "claimed_value": f"{fr.numerator}/{fr.denominator}",
            "source": "M2 exact DP export", "tree": tree}


if __name__ == "__main__":
    obj, K, N, path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    s = export(obj, K, N, letters="--letters" in sys.argv)
    with open(path, "w") as f:
        json.dump(s, f, separators=(",", ":"))
    print(path, s["claimed_value"])
