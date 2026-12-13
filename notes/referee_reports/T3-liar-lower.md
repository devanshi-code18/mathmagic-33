# Referee verdict: liar-sorting lower bound N_K(e) >= K·e + S(K) 2026-12-13)

SOUND for every K >= 2 and every e (false for K = 1: N_1(e) = 0; T3's write-up says K >= 2).
- Case 1 (noiseless prefix strategy fails to determine the order): s* extends every prefix answer, same questions asked, incomparable adjacent pair never queried. Case 2: compressed tree is a valid sorting tree, depth >= S(K); counting n1 - (S(K) - (K-1)) = (K-1)(e+1) - 1 and pigeonhole correct; final transcript has <= e lies under both s and s'. Early stopping / fewer games covered (padding); randomized strategies reduce to fixed coin flips.
- Computation, two independent exact solvers (brute force over per-order lie counts; per-pair differences + Berlekamp volume pruning), each also failing at one game fewer: K=3 e=0-3: 3, 6, 9, 12; K=4 e=0-3: 5, 9, 13, 17; K=5 e=0-3: 7, 12, 17, 22 (both solvers through e=1, second alone for e=2-3); N_6(1) = 16. All = K·e + S(K).
- Literature: Lakshmanan–Ravikumar–Ganesan 1991 give only Omega(n log n + en); Long 1992 Omega(n log n) + e(n-1) and O(n log n + en); RGL 1987 (e+1)(n-1) for the maximum; Hoffmann et al. 2012 min/max only. Exact additive bound with K per lie looks NEW (1991 paper and Bagchi 1992 full texts paywalled; abstracts and secondary quotes only).
=> With T3's certified upper bounds (K = 3..7, under review), N_K(e) = K·e + S(K) exactly for those K.
