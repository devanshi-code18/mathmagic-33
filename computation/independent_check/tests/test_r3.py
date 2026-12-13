"""closed-form three-game R value == recursion over children down to the (tested) closed V2."""
import sys; sys.path.insert(0, '.')
import numpy as np, fast, rtrunc
rng = np.random.default_rng(7)
for K in (3, 4, 5, 6, 7):
    rtrunc.setup(K)
    inc = fast.G.inc.astype(np.int16)
    for t in range(80):
        m = int(rng.integers(1, min(fast.G.nO, 400) + 1))
        sel = np.sort(rng.choice(fast.G.nO, m, replace=False))
        a = rng.integers(0, int(rng.integers(1, 6)), size=(3, m)).astype(np.int16)
        rtrunc.V3_CLOSED = True; x = rtrunc.r_h(a, inc[:, sel], 3); x4 = rtrunc.r_h(a, inc[:, sel], 4)
        rtrunc.V3_CLOSED = False; y = rtrunc.r_h(a, inc[:, sel], 3); y4 = rtrunc.r_h(a, inc[:, sel], 4)
        assert (x == y).all() and (x4 == y4).all(), (K, t)
    if K <= 5:
        for t in range(40):
            a = rng.integers(0, 4, size=(2, fast.G.nO)).astype(np.int16)
            rtrunc.V3_CLOSED = True; x = rtrunc.r_h(a, inc, 3)
            y = fast.r_v_sub(a, inc, 3, closed=False)
            assert (x == y).all(), (K, 'brute', t)
print('closed-form R V3 OK')
