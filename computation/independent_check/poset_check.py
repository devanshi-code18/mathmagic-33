"""Independent combinatorial check of T(K) (finding F2).
g(K) = max over adaptive comparison strategies (each comparison between incomparable
elements) of the minimum, over outcome paths, of the number of comparisons until the
poset is a chain.  F2 claims T(K) = g(K).
State: poset as transitive closure (K bitmasks of elements below), canonical up to relabelling."""
import itertools
import sys
from functools import lru_cache

sys.setrecursionlimit(10000)


def closure_add(down, x, y, K):
    """add x > y (y below x) and close transitively. down[i] = bitmask of elements below i."""
    down = list(down)
    below_y = down[y] | (1 << y)
    # every element above-or-equal x gets below_y
    for i in range(K):
        if i == x or (down[i] >> x) & 1:
            down[i] |= below_y
    return tuple(down)


def canon(down, K):
    up = [sum(1 for j in range(K) if (down[j] >> i) & 1) for i in range(K)]
    dn = [bin(down[i]).count("1") for i in range(K)]
    sig = [(dn[i], up[i]) for i in range(K)]
    order = sorted(range(K), key=lambda i: sig[i])
    groups = []
    for i in order:
        if groups and sig[groups[-1][0]] == sig[i]:
            groups[-1].append(i)
        else:
            groups.append([i])
    best = None
    for parts in itertools.product(*[itertools.permutations(g) for g in groups]):
        p = [x for part in parts for x in part]  # new index a -> old p[a]
        inv = {old: a for a, old in enumerate(p)}
        t = tuple(sum(1 << inv[j] for j in range(K) if (down[p[a]] >> j) & 1) for a in range(K))
        if best is None or t < best:
            best = t
    return best


def g(K):
    @lru_cache(maxsize=None)
    def f(down):
        best = None
        for x in range(K):
            for y in range(x + 1, K):
                if (down[x] >> y) & 1 or (down[y] >> x) & 1:
                    continue
                a = f(canon(closure_add(down, x, y, K), K))
                b = f(canon(closure_add(down, y, x, K), K))
                v = 1 + min(a, b)
                if best is None or v > best:
                    best = v
        return 0 if best is None else best  # no incomparable pair: chain

    v = f(canon(tuple([0] * K), K))
    return v, f.cache_info().currsize


if __name__ == "__main__":
    for K in range(int(sys.argv[2]) if len(sys.argv) > 2 else 2, int(sys.argv[1]) + 1):
        v, n = g(K)
        print(f"K={K} g(K)={v} posets={n}", flush=True)
