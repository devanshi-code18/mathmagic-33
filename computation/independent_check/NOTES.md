# M2 findings

## F1. Friedman's tables are exactly optimal (CHECKED, M2)
All 40 R entries (K=2..6, N=0..7) and all 78 W entries (K=2..7, N=0..12) equal the
exact optimum. Exported optimal trees for each entry evaluate (evaluate.py) to the same
value (achievability check independent of the DP).

## F2. R equals the trivial bound (4/3)^N / K! exactly up to a threshold T(K)
Bound: each of the 2^N leaves has weight max_s 2^{a_s} <= 2^N, so
P(R) <= 4^N / (K! 3^N). Equality iff every leaf has an order consistent with all N
results, i.e. every game is between players incomparable in the transitive closure of
earlier results (otherwise one outcome closes a cycle). So equality holds iff some
adaptive comparison strategy keeps the poset non-total for N-1 comparisons on every
path; T(K) <= floor(log2 K!) (a tree whose leaves are distinct total orders, all at
depth >= T, has >= 2^T leaves).
Computed (exact DP): T(2)=1, T(3)=2, T(4)=4, T(5)=6, T(6)=9, T(7)=11.
floor(log2 K!) = 1, 2, 4, 6, 9, 12: K=7 is the first K with T(K) < floor(log2 K!)
(R K=7 N=12 = 1042432/167403915 < 1048576/167403915 = bound).
Label: bound PROVED (above); T values CHECKED (M2 only).

## F3. g(K) by poset DP (poset_check.py): g = 1, 2, 4, 6, 9, 11, 14, 18 for K = 2..9
Poset class counts 2, 5, 16, 63, 318, 2045, 16999, 183231 match the known numbers of
unlabelled posets. With F2: R_opt(K, N) = (4/3)^N / K! iff N <= g(K); new exact values
for K=8 (N<=14) and K=9 (N<=18).

## F4. Replays
M1 trees R K6N7, K7N12, K7N16 and M3 trees W K3N20, K4N20, K5N18, K6N17, K7N12, K7N15,
K8N12, K8N14 evaluate exactly to their claimed values (evaluate.py).

## F5. M3 W policies and lemma
All 226 M3 DAG policies (d-keyed; K8 N13/N14 skipped for memory, their trees replayed
instead) replay (dagreplay.py) exactly to M3's values. M3 trees W K7N16, K8N15, K8N16
evaluate to M3's values. M3's last-game lemma V1 = 2 S_a + max(S_a, 2 S_b) equals M2's
exact one-game value on 3000 posteriors (tests/test_lastgame_lemma.py).
