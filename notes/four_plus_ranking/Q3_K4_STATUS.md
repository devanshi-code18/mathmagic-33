# K = 4: LE's min-margin rule and the Θ(N·F_4^N) program (Q3, 2026-12-14)

Labels: LEAN, PROVED (hand), CHECKED (exact computation), HYPOTHESIS. Notation: ρ = p/q, s = ρ^{1/4}, F_4 = p^{3/4}q^{1/4} + q^{3/4}p^{1/4} = q·s(s²+1). Target: (a) 1 − P_LE(4,N) ≤ C·N·F_4^N; (b) 1 − P*_R(4,N) ≥ c·N·F_4^N.

## What closed

**LEAN, any K** (`lean/three_players/MM33Q3/LERuleK.lean`): LE's rule ported to the shared model for every K ≥ 2 and every valid tie-breaking.
- `MM33Q3.LK.tree_mle` / `leRankingK_mle`: for 1/2 ≤ p ≤ 1, every N, path ω and order σ, P(ω | σ) ≤ P(ω | LE's guess at ω). The guess is always a maximum-likelihood order.
- `MM33Q3.LK.leRankingK_decoding_optimal`: replacing LE's guesses by any function of the path cannot increase the ranking success. At K ≥ 4, the whole gap to the optimum is in the choice of games.

**PROVED (hand), any K: the runner-up chain.** Work π-relative: the state is the vector of π-oriented pair scores, all ≥ 0 (LE's `Consistent`). Then S_1 = Σ scores, and the runner-up value is S_2 = S_1 − 2m, where m = the minimum adjacent score. Any other order inverts at least one adjacent pair, and the cheapest single adjacent swap costs m.

Since P(ω | σ) = (pq)^{N/2} ρ^{S_σ/2} and S_2 moves by exactly ±1 per game (parity):

  A_N/K! ≤ 1 − P_LE(K,N) ≤ (K!−1)·A_N/K!,  where A_N = Σ_{ω ∈ {0,1}^N} Π_steps (p if S_2 goes up, else q).

The chain is truth-free. Each step plays the minimum adjacent pair: its score goes up, or goes down, or (at score 0) the pair is swapped with score 1 and the old non-adjacent scores are relabelled. This is the K-player analogue of the D-process, but for LE's own dynamics.

**CHECKED, K = 4** (`src/q3_runnerup_chain.cpp`), p = 0.99:
- A_N/F_4^N = 6134 (N = 20), 12360 (40), 17183 (60), 19497 (70), 21800 (80), 24099 (90), 26397 (100), 28695 (110), 30993 (120), 33291 (130), 35589 (140).
- The increment per game settles at 229.79 from N = 100 on, so d = 1 for the runner-up sum.
- Consistency check: LE's Bayes error at N = 60 (average over the 24 start orders, `q3_le_mm.cpp`) is 747.3·F^60, inside [A/24, 23A/24] = [716, 16467]·F^60.

**PROVED (hand), K = 4 critical structure.**
- Under the F_4-normalized truth kernel (p/F = s³/(s²+1), q/F = 1/(s(s²+1))), one played pile has harmonic exponents s^{−1} and s^{−3}.
- A balanced rise of the three adjacent piles has first-passage weight s³ per level; a fall has s^{−3} per level. So rise-then-fall is critical (weight 1 per height), which is the C_{1/4} rate.
- The error-sustaining class is a 3-cycle on three consecutive positions, with the fourth player's pile growing (3 natural : 1 against = the C_{1/4} tilt).

**CHECKED, K = 4: LE against the exact optimum** at p = 2/3 (`src/q3_le_vs_opt_k4.py`). This uses LE's exact Bayes error from the π-relative chain (the error is summed as non-best likelihood terms, no subtraction) and the optimum 1 − R(4,N) from `computation/ranking_dp/results/R_K4.tsv`.
- LE is exactly optimal for N ≤ 3 and suboptimal from N = 4.
- Ratio LE error / optimal error: 1.0095 (N = 4), 1.0130 (5), 1.0022 (6), 1.0150 (7), 1.0095 (10), 1.0125 (20), 1.0158 (30), 1.0187 (40), 1.0218 (50), 1.0251 (60), 1.0284 (70), 1.0302 (77).
- So LE stays within about 3% of the optimum through N = 77, but the ratio is still creeping up (about 3·10⁻⁴ per game). This range does not settle whether the ratio stays bounded, which is what (a) + (b) would prove.

## What did not close, and why

1. **(a) is open.** The K = 3 Lean proof (`k3_error_upper`) ran on LD's D-process. That is a relaxation whose reachable states satisfy b − c ≤ 2, not LE's own dynamics.
   - LE's own chain already escapes that bound at K = 3 (CHECKED): scores (6,4,2), with S-values (12, 8, 0), are reached in 24 games, and there the K = 3 pair (VQ, WQ) violates the one-step inequality (ratio 1.13).
   - At K = 4 there is no D-process at all.
   - So (a) needs either a K = 4 relaxation with a Reach-type bound, or explicit (V, W) on the 6-score chain.
2. **LP search for (V, W) (CHECKED, negative so far)** (`src/q3_lyap_lp.py`). Basis: exponentials in the top sorted S-values, exponents in {−3, …, 1} in steps of 1/2, plus copies switched on when S_2 = S_3.
   - On the K = 3 LE chain the LP is feasible on states of depth ≤ 40.
   - The same solution fails at depth ≤ 100: one-step ratio 1.0315, and V drops to 2·10⁻⁷ < 1.
   - At depth 90 the LP is numerically ill-conditioned (basis values span about 10⁸⁶).
   - Not run at scale for K = 4.
3. **(b) not attempted.** Min-margin play is not optimal at K = 4 (`NOTES.md`: fails from N = 18), so the optimum has no min-margin/value-function characterization. A lower bound c·N·F_4^N valid for every strategy needs a converse that counts the free switching time. LE's converse loses ρ^{O(√N)}.

## Suggested route for (a)

Look for a K = 4 relaxation: a lumped chain on sorted S-values (S_1, S_2, S_3, …) whose path sum dominates A_N and whose reachable set is Reach-bounded, as for LD's D-process. Then build (V, W) from:
- the A-class eigenfunction (balanced 3 piles, s-exponents), and
- the 3-cycle functions of `MM33Q3/Upper.lean` (VQ = t^{(S1−2S2+S3)/2} and the three WQ terms), lifted to the consecutive triples, with s in place of t.

HYPOTHESIS: such a pair exists, and (a) holds with the same structure as Theorem U.
