# Q3: winner error of two explicit rules at K = 3 (forward DP, truth = 0 > 1 > 2, probability pruning).
#  forest_winner: LE's directed-forest rule (merge two roots; else replay a minimum-margin edge;
#                 delete an edge at margin 0; guess a root). Tie-breaks: first roots / lexicographic min edge.
#  le_rule_winner: LE's adjacent min-margin ranking rule, winner guessed by MAP from the final records.
# Usage: python3 q3_forest_minmargin.py  (prints error and error/F^N at p = 8/9)
import collections, itertools, math

def forest_winner(K, N, p, prune, checkpoints):
    q = 1 - p
    def roots(E):
        has_in = set(v for (u, v, m) in E)
        return [x for x in range(K) if x not in has_in]
    dist = {frozenset(): 1.0}; out = {}
    for t in range(1, N + 1):
        nd = collections.defaultdict(float)
        for E, w in dist.items():
            Rt = roots(E)
            if len(Rt) > 1:
                a, b = Rt[0], Rt[1]
                for tw, pr in ((True, p), (False, q)):
                    win = min(a, b) if tw else max(a, b); lose = max(a, b) if tw else min(a, b)
                    E2 = frozenset(set(E) | {(win, lose, 1)})
                    if w * pr > prune: nd[E2] += w * pr
            else:
                u, v, m = min(E, key=lambda e: (e[2], e[0], e[1]))
                for tw, pr in ((True, p), (False, q)):
                    uwins = (tw and u < v) or ((not tw) and u > v)
                    S = set(E); S.remove((u, v, m))
                    if uwins: S.add((u, v, m + 1))
                    elif m - 1 > 0: S.add((u, v, m - 1))
                    if w * pr > prune: nd[frozenset(S)] += w * pr
        dist = nd
        if t in checkpoints:
            out[t] = sum(w for E, w in dist.items() if roots(E)[0] != 0)
    return out

def le_rule_winner(K, N, p, prune, checkpoints):
    q = 1 - p; rho = p / q
    pairs = [(i, j) for i in range(K) for j in range(i + 1, K)]; pidx = {e: k for k, e in enumerate(pairs)}
    perms = list(itertools.permutations(range(K)))
    def S(sig, d):
        pos = {v: i for i, v in enumerate(sig)}
        return sum(d[k] if pos[i] < pos[j] else -d[k] for (i, j), k in pidx.items())
    dist = {(tuple(range(K)), tuple([0] * len(pairs))): 1.0}; out = {}
    for t in range(1, N + 1):
        nd = collections.defaultdict(float)
        for (pi, d), w in dist.items():
            best = None; bk = None
            for k in range(K - 1):
                a, b = pi[k], pi[k + 1]
                rec = d[pidx[(a, b)]] if a < b else -d[pidx[(b, a)]]
                if best is None or rec < best: best = rec; bk = k
            a, b = pi[bk], pi[bk + 1]; e = pidx[(min(a, b), max(a, b))]
            for tw, pr in ((True, p), (False, q)):
                dd = list(d); dd[e] += 1 if tw else -1
                winner = min(a, b) if tw else max(a, b)
                npi = pi
                if best == 0 and winner == b:
                    l = list(pi); l[bk], l[bk + 1] = l[bk + 1], l[bk]; npi = tuple(l)
                if w * pr > prune: nd[(npi, tuple(dd))] += w * pr
        dist = nd
        if t in checkpoints:
            byd = collections.defaultdict(float)
            for (pi, d), w in dist.items(): byd[d] += w
            err = 0
            for d, w in byd.items():
                ls = {sig: S(sig, d) for sig in perms}; m = max(ls.values())
                wx = collections.defaultdict(float)
                for sig, s in ls.items(): wx[sig[0]] += rho ** ((s - m) / 2)
                top = max(wx.values()); winners = [x for x, v in wx.items() if abs(v - top) < 1e-12 * top]
                err += w * (1 - ((1.0 / len(winners)) if 0 in winners else 0.0))
            out[t] = err
    return out

if __name__ == "__main__":
    p = 8 / 9; F = (1 / 9) * 2 * 3
    for t, e in sorted(forest_winner(3, 300, p, 1e-80, (25, 50, 100, 150, 200, 250, 300)).items()):
        print("forest", t, e, e / F ** t)
    for t, e in sorted(le_rule_winner(3, 200, p, 1e-70, (25, 50, 100, 150, 200)).items()):
        print("minmargin", t, e, e / F ** t)
