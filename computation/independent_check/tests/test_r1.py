"""closed-form R one-game value == brute masked computation, random exponent vectors."""
import sys; sys.path.insert(0,'.')
import numpy as np, fast
rng = np.random.default_rng(0)
for K in (3,4,5,6):
    fast.setup('R', K, False)
    G = fast.G
    for t in range(200):
        a = rng.integers(0, rng.integers(1,6), size=(4, G.nO)).astype(np.int16)
        inc = G.inc.astype(np.int16)
        for r in (1,2):
            x = fast.r_v_sub(a, inc, r, closed=True); y = fast.r_v_sub(a, inc, r, closed=False)
            assert (x == y).all(), (K, r)
print('closed-form R V1 OK')
