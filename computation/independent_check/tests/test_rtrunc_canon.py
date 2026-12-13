"""batched children_canon == scalar canon on each child; random and reachable states."""
import sys, time; sys.path.insert(0, '.')
import numpy as np, rtrunc
rng = np.random.default_rng(3)
for K in (3, 4, 5, 6, 7):
    rtrunc.setup(K); rtrunc.set_code(24, rtrunc.NO)
    tb = ts = 0.0; n = 0
    for trial in range(60):
        m = int(rng.integers(1, min(rtrunc.NO, 600) + 1))
        idx = np.sort(rng.choice(rtrunc.NO, m, replace=False)).astype(np.int64)
        r = int(rng.integers(2, 9))
        lev = rng.integers(0, r, m).astype(np.int64)
        if trial % 3 == 0:  # structured: few levels, symmetric-ish
            lev = np.full(m, r - 1, dtype=np.int64)
        lev[rng.integers(0, m)] = r - 1
        t0 = time.time(); kb, tt = rtrunc.children_canon(idx, lev, r); tb += time.time() - t0
        t0 = time.time()
        A = rtrunc.AB[:, idx]
        c = 0
        for p in range(rtrunc.P_):
            for beta in (A[p], 1 - A[p]):
                l2 = lev + beta; t = int(l2.max()) - r + 2; keep = l2 >= t
                ks = rtrunc.canon(idx[keep], l2[keep] - t)
                assert ks == kb[c] and t == tt[c], (K, trial, c)
                c += 1
        ts += time.time() - t0; n += 1
    print(K, 'ok', f'batched {tb/n*1e3:.2f} ms/state, scalar {ts/n*1e3:.2f} ms/state')
