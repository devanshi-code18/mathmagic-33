# Independent exact replay of a strategy JSON (no canonical forms, no memo, raw win counts).
# Leaf value: R: max_s prod_{i above j} 2^{w_ij};  W: max_x sum_{s top x} prod_{i above j} 2^{w_ij}.
# P(correct) = sum_leaves value / (K! 3^N).
import sys, json
from fractions import Fraction
from math import factorial
from multiprocessing import Pool
def leafval(w, K, obj):
    full = (1 << K) - 1
    # rs[x][T] = sum_{j in T} w[x][j]
    if obj == 'R':
        h = [0] * (1 << K)
        for T in range(1, 1 << K):
            best = -1
            t = T
            while t:
                x = (t & -t).bit_length() - 1; t &= t - 1
                Tp = T ^ (1 << x)
                v = h[Tp] + sum(w[x][j] for j in range(K) if Tp >> j & 1)
                if v > best: best = v
            h[T] = best
        return 1 << h[full]
    g = [0] * (1 << K); g[0] = 1
    for T in range(1, 1 << K):
        s = 0; t = T
        while t:
            x = (t & -t).bit_length() - 1; t &= t - 1
            Tp = T ^ (1 << x)
            s += g[Tp] << sum(w[x][j] for j in range(K) if Tp >> j & 1)
        g[T] = s
    best = 0
    for x in range(K):
        Tp = full ^ (1 << x)
        v = g[Tp] << sum(w[x][j] for j in range(K) if Tp >> j & 1)
        if v > best: best = v
    return best
def walk(node, w, depth, K, N, obj, out):
    if 'play' not in node:
        assert depth == N, "leaf at wrong depth"
        out.append(leafval(w, K, obj)); return
    i, j = node['play']
    assert i != j and 0 <= i < K and 0 <= j < K
    w[i][j] += 1; walk(node['win'], w, depth + 1, K, N, obj, out); w[i][j] -= 1
    w[j][i] += 1; walk(node['loss'], w, depth + 1, K, N, obj, out); w[j][i] -= 1
def collect(node, w, depth, split, jobs):
    if depth == split or 'play' not in node:
        jobs.append((node, [row[:] for row in w], depth)); return
    i, j = node['play']
    w[i][j] += 1; collect(node['win'], w, depth + 1, split, jobs); w[i][j] -= 1
    w[j][i] += 1; collect(node['loss'], w, depth + 1, split, jobs); w[j][i] -= 1
def work(a):
    node, w, depth, K, N, obj = a
    out = []; walk(node, w, depth, K, N, obj, out); return sum(out), len(out)
if __name__ == '__main__':
    S = json.load(open(sys.argv[1]))
    K, N, obj = S['K'], S['N'], S['objective']
    jobs = []
    collect(S['tree'], [[0] * K for _ in range(K)], 0, min(N, 7), jobs)
    with Pool(min(64, len(jobs))) as p:
        res = p.map(work, [(n, w, d, K, N, obj) for (n, w, d) in jobs])
    tot = sum(r[0] for r in res); nl = sum(r[1] for r in res)
    assert nl == 2 ** N
    v = Fraction(tot, factorial(K) * 3 ** N)
    print(f"replay {sys.argv[1]}: {obj} K={K} N={N} leaves={nl} sum={tot} P={v} = {float(v):.10f}")
