# Root upper bound for W via per-player (wins, losses) state.
# For a leaf and hypothesis x: sum_{s top x} 2^{#consistent} = 2^{w_x} * sum_sigma 2^{c_sigma},
# and sum_sigma 2^{c_sigma} <= (K-1)! (2^m + 1)/2, m = #games not involving x (E c = m/2, convexity).
import sys
from functools import lru_cache
from fractions import Fraction as F
from math import factorial
K, N = int(sys.argv[1]), int(sys.argv[2])
sys.setrecursionlimit(10000)
@lru_cache(maxsize=None)
def V(state, r):
    if r == 0:
        return max((1 << w) * ((1 << (N - w - l)) + 1) for (w, l) in state)
    best = 0
    st = list(state)
    seen = set()
    for a in range(K):
        for b in range(K):
            if a == b: continue
            key = (st[a], st[b])
            if key in seen: continue
            seen.add(key)
            # a beats b, and b beats a
            s1 = st[:]; s1[a] = (st[a][0] + 1, st[a][1]); s1[b] = (st[b][0], st[b][1] + 1)
            s2 = st[:]; s2[b] = (st[b][0] + 1, st[b][1]); s2[a] = (st[a][0], st[a][1] + 1)
            v = V(tuple(sorted(s1)), r - 1) + V(tuple(sorted(s2)), r - 1)
            if v > best: best = v
    return best
tot = V(tuple([(0, 0)] * K), N)
val = F(tot * factorial(K - 1), 2 * factorial(K) * 3**N)
print("W", K, N, "wl-bound", val, float(val), "states", V.cache_info().currsize)
