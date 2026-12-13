# MM33 M1: exact solver, ranking objective (R)

## Method
- d_ij = #(i beat j) - #(j beat i). P(results | order s) = 2^{(N + S_s(d))/2} / 3^N, S_s = sum of d_ij over pairs with i above j in s.
- Weight V(d,r): V(d,0) = 2^{max_s A_s(d)}, A_s = sum over pairs ordered by s of max(d_uv, 0) (max via subset DP, O(2^K K^2)).
  V(d,r) = max_{i<j} f+ V(d+e_ij, r-1) + f- V(d-e_ij, r-1), f = 1 if the result increases |d_ij|, 2 if it decreases it.
  P*(K,N) = V(0,N) / (K! 3^N). Exact 128-bit integers.
- Symmetry: S_K relabelling and global reversal d -> -d. Canonical form = lex-min column-major upper triangle over orderings that respect an invariant vertex partition (iterated row-multiset refinement), then min over the two signs.
- Layers L_k = canonical d with sum|d_ij| = k (BFS by canonical augmentation, k <= Nmax-2), stored as exact 64-bit ranks within the k-shell, sorted by hash with a bucket directory; tables V(., r) on L_0..L_{Nmax-r} for r >= 2; r = 1 evaluated in closed form from M_ij = max agreement over orders with i above j. One run gives every N <= Nmax.

## Files
- `src/rsolve.cpp` solver. `./build.sh`, then `./rsolve K Nmax [threads] [outdir] [strategy_maxN] [noneg]`.
- `src/brute.py` reference without the d-reduction (minimax over result multisets, leaf = max over all K! orders of the product of game probabilities).
- `src/replay.py` strategy replayer: propagates, for every true order, the probability of a correct final guess through the policy using only the 2/3 rule.
- `results/R_K{K}.tsv` K, N, weight V(0,N), probability, decimal, optimal pairs after A beats B in game 1.
- `results/strat/R_K{K}_N{N}.txt` policy: `M r d.. -> i j opt p..` (move at state (d,r), first optimal pair in PAIRS order, plus all optimal pair indices), `G d.. -> order` (final guess). `python3 src/replay.py <file>` recomputes the value.
- `src/friedman_R.txt`, `src/compare.py` comparison with Friedman's table.

## Checks
- `rsolve ... noneg` (no reversal symmetry) gives identical values.
- brute.py agrees: K=2 N<=8, K=3 N<=7, K=4 N<=6, K=5 N<=4, K=6 N<=3.
- every strategy file replays to its stated value.
