# Referee verdicts: Math Magic #33, Q2 agent's hand proofs (bundle 1156341223774787, THEOREMS_Q2.md)

Independent hostile referee, 2026-12-13.

**All three hand proofs are SOUND. The λ(Y_k) values are reproduced exactly by an independent solver.**

Definitions, as formalized in the bundle:
- e(P): number of linear extensions.
- f(P): the largest k such that canReach(Ext P, k).
- λ(P) = log₂ e(P) − f(P).
- δ(K) = log₂ K! − g(K).
- Y_k: winners y_0 < … < y_{k−1} form a chain, and each loser x_i < y_i (tools/q2/fam.py: k+i < i).

## 1. e(Y_k) = (2k−1)!!: SOUND
- By transitivity, x_i < y_i ≤ y_{k−1}, so y_{k−1} is the unique maximum and every linear extension ends with it.
- Removing y_{k−1} leaves Y_{k−1} plus x_{k−1}, which is now incomparable to everything.
- Inserting a free element into an order of 2k−2 elements gives 2k−1 positions. So e(Y_k) = (2k−1)·e(Y_{k−1}), with e(Y_1) = 1.
- Checked numerically for k ≤ 7: 3, 15, 105, 945, 10395, 135135.

## 2. δ(2k) ≤ δ(k) + λ(Y_k) and δ(2k+1) ≤ δ(k) + λ(Y_{k+1}): SOUND
- Input: gNR_pairs_ge, k + g(k) + f(Y_k + A_m) ≤ g(2k+m). This is Lean, kernel-checked; I did not rebuild it.
- **m = 0.** Use (2k)! = 2^k·k!·(2k−1)!!. Then δ(2k) ≤ log₂(2k)! − k − g(k) − f(Y_k) = δ(k) + λ(Y_k).
- **m = 1.**
  - Y_{k+1} = (Y_k + A_1) ⊕ {y_k}: y_k lies above every element, and x_k is incomparable to the rest.
  - Theorem A (fR_osum) gives f(Y_{k+1}) = f(Y_k + A_1) + f(pt) = f(Y_k + A_1).
  - log₂(2k+1)! = k + log₂ k! + log₂(2k+1)!!.
  - Together these give the stated bound.
- **Consequence.** If λ(Y_k) ≤ C, then δ(K) ≤ δ(⌊K/2⌋) + C, so δ(K) ≤ C·log₂ K, using δ(1) = 0. Also δ ≥ 0 by L1. The boundedness of λ(Y_k) is itself still an open hypothesis.
- **Numerical check with the Lean-verified g(2..13).** All 12 inequalities K = 2..13 hold. Equality holds at K = 3, 4, 5, 7, 8 and 13. For example, δ(13) = 1.5359 = δ(6) + λ(Y_7).

## 3. g(n) ≥ n − s₂(n) + f(H_n): SOUND
- Each knockout join compares the roots (maxima) of two isomorphic equal-rank trees. The swap of the two trees is an automorphism exchanging the two roots.
- So L3 (fR_swap) gives f(P) ≥ 1 + f(P + a<b), and both outcomes are isomorphic.
- Merging singletons as a binary counter takes n − s₂(n) joins and ends at the binomial heap H_n.
- By the same symmetry, each join halves e. So e(H_n) = n!/2^{n−s₂(n)}, and δ(n) ≤ λ(H_n).
- **Numerical check.** I computed f(H_n) independently for n = 3..12: 1, 1, 3, 5, 7, 7, 11, 13, 16, 17.
  - The bound n − s₂(n) + f(H_n) gives 2, 4, 6, 9, 11, 14, 18, 21, 24, 27.
  - That equals g(n) for n ≤ 11, and is 27 < g(12) = 28. So the opening is not optimal at n = 12.

## 4. λ(Y_k), k = 2..7: CHECKED, matches the claim exactly
I wrote my own C++ solver, without reusing the bundle's tools. It computes the exact canReach recursion on posets (transitive closure as bitmasks), with linear extensions counted by a DP over down-sets, memoization, and the pruning bound 2^f ≤ e.

| k | e(Y_k) | log₂ e | f(Y_k) | λ(Y_k) | claimed |
|---|---|---|---|---|---|
| 2 | 3 | 1.585 | 1 | 0.585 | .585 |
| 3 | 15 | 3.907 | 3 | 0.907 | .907 |
| 4 | 105 | 6.714 | 6 | 0.714 | .714 |
| 5 | 945 | 9.884 | 9 | 0.884 | .884 |
| 6 | 10395 | 13.344 | 12 | 1.344 | 1.344 |
| 7 | 135135 | 17.044 | 16 | 1.044 | 1.044 |

- f(Y_6) = 12 and f(Y_7) = 16 are each one below ⌊log₂ e⌋. The solver proved f ≥ 13 and f ≥ 17 impossible by exhaustive search: 76k and 535k states.
- **Solver validation.** It reproduces the Lean-verified g(2..8) = 1, 2, 4, 6, 9, 11, 14.
- Runtime: under 10 s for k = 7.
