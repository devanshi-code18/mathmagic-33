# Q3: the three-player winner error, prefactor numerics

Status labels: CHECKED (exact or exhaustive computation, reproducible from the scripts here) or HYPOTHESIS. Nothing in this note is Lean.

Notation: p in (1/2,1), q = 1−p, ρ = p/q, t = ρ^{1/3}, F = p^{2/3}q^{1/3} + p^{1/3}q^{2/3} = e^{−C_{1/3}(p)}, C_a(p) = −log(p^{1−a}q^a + q^{1−a}p^a). Uniform prior on the 6 orders, N games, error = 1 − success.

## 1. Optimal winner strategy (CHECKED)

`q3_k3dp.c` (mode 1) is an exact backward DP over the net records (d01, d02, d12), in log domain: E_r(d) = min over the 3 pairs of E_{r−1}(d+e) + E_{r−1}(d−e), with leaf E_0 = Σ_{σ : top σ ≠ x*} L_σ, where L_σ = ρ^{S_σ/2} and x* = argmax_x Σ_{top σ = x} L_σ. The error is (pq)^{N/2} E_N(0)/6. It reproduces M2's exact W(3,N) at p = 2/3 for N = 5, 8, 11 (148/243, 13256/19683, 128848/177147).

(1 − P*_W(3,N))/F^N:

| N | p = 3/4 | p = 8/9 (t=2) | p = 27/28 (t=3) | p = 0.99 |
|---|---|---|---|---|
| 50 | 0.574316 | 0.799841 | 1.028427 | 1.346061 |
| 100 | 0.676116 | 0.873618 | 1.036958 | 1.346311 |
| 150 | 0.742064 | 0.886489 | 1.037037 | 1.346311 |
| 200 | 0.783869 | 0.888540 | 1.037037 | 1.346311 |
| 300 | 0.826130 | 0.888884 | 1.037037 | 1.346311 |
| 400 | 0.842003 | 0.888889 | 1.037037 | 1.346311 |
| 600 | 0.849820 | 0.888889 | 1.037037 | 1.346311 |

The ratio converges: d = 0 for the optimal winner strategy, with limit constant

**κ(t) = lim (1 − P*_W(3,N))/F^N = 2(t² + t + 2)/(9t)**, t = ρ^{1/3} (CHECKED).

Values at N = 300–600 against the formula: t = 2: 0.8888888894 (8/9); t = 5/2: 0.9555555556 (43/45); t = 3: 1.0370370370 (28/27); t = 7/2: 1.1269841270 (71/63); t = 4: 1.2222222222 (11/9); t = 5: 1.4222222222 (64/45); p = 0.99: 1.3463106416 (formula 1.3463106); p = 3/4: 0.84982 at N = 600, still rising toward 0.85089. The formula was fitted by exact rational reconstruction (9t²κ is the cubic 2t³ + 2t² + 4t through six rational points) and checked at two irrational points.

Bug in the first version of this note (retracted): the leaf error was computed as Σ_σ L_σ − max_x Σ_{top σ = x} L_σ. At large p the subtraction cancels catastrophically in double precision: near-tie leaves where the non-best terms are below about 1e−16 of the best were lost. That produced a spurious decay of the ratio and the wrong claims "o(F^N)", "rate C_{1/2}" and "F^N·ρ^{−Θ(√N)}". The fixed code sums only the non-best terms, with no subtraction. The same bug affected the ranking mode (mode 0) of the old code at large p; the fixed mode 0 agrees with LE's rule to 9 digits (t = 3, N = 300: 186.975308642 for err·F^{−N}).

## 2. Explicit rules (CHECKED, `q3_forest_minmargin.py`, p = 8/9, truth 0 > 1 > 2)

| N | forest rule (1 − success)/F^N | min-margin ranking rule as winner rule (MAP winner) /F^N |
|---|---|---|
| 25 | 0.4974 | 1.1996 |
| 50 | 0.5857 | 2.4347 |
| 100 | 0.6428 | 5.3719 |
| 150 | 0.6532 | 8.5399 |
| 200 | 0.6550 | 11.7648 |
| 250 | 0.6553 | |
| 300 | 0.6553 | |

- Forest rule: the ratio converges (0.6553 with these tie-breaks): prefactor Θ(1), d = 0.
- LE's adjacent min-margin ranking rule used for the winner: the ratio grows linearly (increments 3.17, 3.22 per 50 games): d = 1, as for ranking (where the optimal rule has the Lean theorem `MM33Q3.k3_error_Theta`).

## 3. Answer to "do the optimal and explicit rules share the prefactor?" (K = 3)

- Ranking: yes, exactly. LE's min-margin rule attains P*_R(3,N) (it is a minimum-margin MLE tree in LD's sense; see `MM33Q3.leRanking_optimal`). The error is Θ(N·F^N) (Lean).
- Winner: optimal Θ(F^N) with κ(t) = 2(t² + t + 2)/(9t) (CHECKED). Forest rule Θ(F^N) (CHECKED; its Bayes constant is not computed here, since the 0.6553 above is truth-fixed with label tie-breaks). Min-margin ranking rule used as a winner rule: Θ(N·F^N) behaviour (CHECKED). So the optimal and forest winner rules share the order F^N, and the min-margin rule is worse by a factor N.

Files: `q3_k3dp.c` (`gcc -O3 -fopenmp q3_k3dp.c -lm`; `./a.out p N mode`, mode 0 ranking, 1 winner; prints N, error, error/F^N; N = 600 takes 55 s and 27 GB), `q3_forest_minmargin.py`.
