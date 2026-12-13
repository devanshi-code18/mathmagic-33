# Referee report on T2 (K = 3 winner objective)

Own code only: w3ref.py (exact DP at rational x = p/q; polynomial DP at x -> infinity), checks.py, thm2check_ref.py,
cor5_search.py. Logs in logs/.

| item | verdict | evidence |
|---|---|---|
| Lemma 1 / Cor 1-2 (independent duels) | SOUND | proof checked; (4/3)*duel value == P_W exactly, N <= 10, x in {11/10, 3/2, 2, 3, 9} |
| Theorem 2 (one game left, tie set) | SOUND | proof checked; exact check 29,134 (state, x) cases, M <= 26, 7 values of x |
| Theorem 4 (k-bonacci thresholds -> p = 2/3) | SOUND (one-line gap) | factorisation, Descartes correct; exact sets at theta_k +- 1e-9, k = 3..14. 'theta_k = 2 - theta_k^(1-k), so increases to 2' skips monotonicity: fix: h_k(x) = x^k - 2x^(k-1) + 1, h_k(theta_k) = 0 gives h_(k+1)(theta_k) = 1 - theta_k < 0 < 1 = h_(k+1)(2), so theta_k < theta_(k+1) < 2; then theta_k >= golden ratio and theta_k^(1-k) -> 0 |
| Lemma 5 (interchange identity) | SOUND | exact on 300 random (state, r, x), all ordered pairs |
| Cor 5 first sentence | SOUND | immediate from Lemma 5 |
| Cor 5 "Hence ..." sentence | GAP | needs e optimal in both children of f (near the threshold); "e optimal at t for all p" alone does not give it. No counterexample found (search M + r <= 13) |
| Prop 6 (piece next to p = 1) | SOUND | needs max-of-3 with e lies = 3e + 2 (RGL; adversary also in T3 PROOF.md); x -> infinity DP N <= 40: a_j = 6C(N,j) for j <= floor((N-2)/3), strict at next j, all c_N formulas match |
| Theorem 7 (every game counts) | SOUND (wording fix) | step (i) rule misstated: "raise unless strict maximum" leaves S at (k+1, k+1, k) (492 literal failures for k <= 40); correct rule: lower the played duel if it is at k+1, raise if at k. Closure and x R2 > R1 verified on all 656 S-states k <= 40 at 6 values of x; P_W(3,N+1) > P_W(3,N) exactly for N <= 40 at 10 values of x |
| Theorem 8 (lexicographic posterior, p >= 2/3) | SOUND | proof checked; guess and last-game optimal sets identical at x in {2, 2.01, 3, 3.5, 10, 1000} (M <= 30) and {2, 2.0001, 2.5, 4, 100, 1e6} (M <= 70); differ at x = 1.99, 1.999 (sharp) |
| Theorem 9 (no threshold above 2^(r+1)) | SOUND | coefficient-sum argument checked; identical optimal sets at three x > 2^(r+1) (2^(r+1)+0.001, ~2^(r+1)+3/7, 1e9), r <= 12, M + r <= 28 |
| Values | agree | P_W(3,N), p = 2/3: equal to M3 table N <= 62 and T2 table N <= 160 (exact) |
