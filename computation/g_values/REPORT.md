# Math Magic #33, target T4: g(K)

g(K) = max over non-redundant comparison strategies of the minimum number of comparisons until the order is
total = largest N with optimal ranking probability exactly (4/3)^N/K!.

## Answer
| K | 2-11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---|---|---|---|---|---|---|
| g(K) | 1,2,4,6,9,11,14,18,21,24 | 28 | 31 | 35 | 39 | 43 | 47 |
| floor(log2 K!) | 1,2,4,6,9,12,15,18,21,25 | 28 | 32 | 36 | 40 | 44 | 48 |
| status | CHECKED | CHECKED | CHECKED (Lean: LB) | CHECKED | CHECKED | CHECKED (lower by L4; upper: 10.9M-entry certificate, vcheck OK) | lower PROVED (L4); upper: computed twice, no certificate |

- Hypothesis g(K) = floor(log2(3K!/4)) is false at K = 13 (31, not 32). No constant c gives
  g(K) = floor(log2(K!/c)): K = 9 forces c <= 1.384, K = 13 forces c > 1.450.
- For 2 <= K <= 17: g(K) = floor(log2 K!) - [K in {7, 8, 11, 13, 14, 15, 16, 17}], and
  g(K) = g(K-1) + floor(log2 K) + [K in {6, 9, 12, 14, 15}].
- Loss δ(K) = log2 K! - g(K) lies in [0.47, 1.54] for 3 <= K <= 17; no growth visible.

## Proved (THEORY.md)
- L1 counting bound, L2 monotonicity under adding relations, L3 symmetric comparisons are free,
  L4 g(K+1) >= g(K) + floor(log2(K+1)), L5 g(a+b) >= g(a) + g(b) + M(a,b).
- Theorem A: f(P ⊕ Q) = f(P) + f(Q) for ordinal sums; loss is additive over ordinal sums.
- Loss is unbounded for general posets (Λ^{⊕r}); bounds for the antichain:
  0 <= δ(K) <= Σ_{i<=K} frac(log2 i) = 0.557 K + O(log K). Asymptotics of δ(K) remain open.

## Related families (computed)
- Merging two m-chains: f = 1,2,4,5,7,9,10,12,14,16,17 (m = 1..11; m <= 10 also by a separate width-2 solver, merge.cpp); 2m - f = k+1 on T_k < m <= T_{k+1}
  (HYPOTHESIS: loss Θ(sqrt m)), so merge-based strategies lose without bound.
- Insertion C_m + A_j (j <= 7, m + j <= 18): f in {floor(log2 e) - 1, floor(log2 e)}, loss <= 1.67.

## Literature
Searched public sources for the max-min (best-case) depth of non-redundant sorting trees, sorting games with a
cooperative answerer, saturation and orientation games, pessimal sorting, OEIS for the sequence: no match found.
Closest neighbours: 1/3-2/3 balance of a single comparison (Kahn-Saks, Brightwell-Felsner-Trotter), Fredman's
log2 e(P) + 2n sorting bound, orientation games (Bollobás-Szabó). None studies this quantity.

## Verification
- Positive certificates: strategy DAG (each node: poset, comparison, children up to relabelling).
- Negative certificates: per node and per incomparable pair, a count refutation or a child entry.
- Checkers: verify.py (Python; verify_par.py runs it in parallel) and vcheck.c (C port); no search, no
  canonical forms. K <= 13: both checkers, all certificates. K = 15: both checkers on both certificates. K = 14: vcheck on both,
  Python on the positive one. K = 16: vcheck on the negative certificate (sha256 in NOTES.md).
- K = 17 upper bound: parallel search (gpar3, 1.36e9 table entries, 64-bit fingerprints), repeated with a
  different hash seed. Certificate infeasible (~1e9 entries).
