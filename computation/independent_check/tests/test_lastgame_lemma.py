"""M3's last-game lemma vs M2's exact one-game W value: V1 = 2 S_a + max(S_a, 2 S_b), S sorted desc.
Random posteriors (random exponent vectors) and all reachable states of small depth."""
import sys; sys.path.insert(0, '.')
import numpy as np, wpost
rng = np.random.default_rng(11)
for K in (3, 4, 5, 6, 7):
    wpost.setup(K)
    bad = 0; n = 0
    for t in range(300):
        e = rng.integers(0, int(rng.integers(1, 9)), size=wpost.NO).astype(np.int64)
        E = np.left_shift(np.int64(1), e)[None, :]
        v = int(wpost.w_exact(E, 1)[0])
        S = sorted(E[0].reshape(K, -1).sum(axis=1).tolist(), reverse=True)
        lem = 2 * S[0] + max(S[0], 2 * S[1])
        n += 1; bad += (v != lem)
    # reachable: random game sequences
    for t in range(300):
        c = np.zeros(K * K, dtype=np.int64)
        for g in range(int(rng.integers(0, 12))):
            i, j = rng.choice(K, 2, replace=False); c[i * K + j] += 1
        a = c @ wpost.fast.G.above
        E = np.left_shift(np.int64(1), a - a.min())[None, :]
        v = int(wpost.w_exact(E, 1)[0])
        S = sorted(E[0].reshape(K, -1).sum(axis=1).tolist(), reverse=True)
        lem = 2 * S[0] + max(S[0], 2 * S[1])
        n += 1; bad += (v != lem)
    print(f'K={K}: {n} posteriors, lemma mismatches: {bad}')
