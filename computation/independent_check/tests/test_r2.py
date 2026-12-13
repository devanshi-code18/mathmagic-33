"""closed-form two-game R value == brute masked recursion (fast.r_v_sub, closed=False)."""
import sys; sys.path.insert(0, '.')
import numpy as np, fast, rtrunc
rng = np.random.default_rng(5)
for K in (3, 4, 5, 6):
    rtrunc.setup(K)
    inc = fast.G.inc.astype(np.int16)
    for t in range(150):
        m = int(rng.integers(1, fast.G.nO + 1))
        sel = np.sort(rng.choice(fast.G.nO, m, replace=False))
        a = rng.integers(0, int(rng.integers(1, 5)), size=(3, m)).astype(np.int16)
        for r in (1, 2, 3):
            x = rtrunc.r_h(a, inc[:, sel], r); y = fast.r_v_sub(a, inc[:, sel], r, closed=False)
            assert (x == y).all(), (K, r, t)
print('closed-form R V2 OK')
