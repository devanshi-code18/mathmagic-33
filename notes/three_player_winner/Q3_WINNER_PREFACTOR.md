> **RETRACTED (2026-12-13).** The optimal-winner numbers in this note came from a floating-point cancellation bug (leaf error computed as total minus best group). With the error summed directly, the optimal winner error for 3 players is Θ(F^N), with (1 − P*_W(3,N))/F^N → 2(t² + t + 2)/(9t), t = ρ^{1/3} (CHECKED). The claims "o(F^N)", "rate C_{1/2}" and "F^N·ρ^{−Θ(√N)}" below are wrong. The explicit-rule rows (forest, min-margin) are unaffected. A corrected note will replace this file.

# Q3: the three-player winner error, prefactor numerics

Status labels: CHECKED (exact or exhaustive computation, reproducible from the scripts here) or HYPOTHESIS. Nothing in this note is Lean.

Notation: p in (1/2,1), q = 1−p, ρ = p/q, t = ρ^{1/3}, F = p^{2/3}q^{1/3} + p^{1/3}q^{2/3} = e^{−C_{1/3}(p)}, C_a(p) = −log(p^{1−a}q^a + q^{1−a}p^a). Uniform prior on the 6 orders, N games, error = 1 − success.

## 1. Optimal winner strategy (CHECKED)

`q3_k3dp.c` (mode 1) is an exact backward DP over net records (d01, d02, d12) in log domain: E_r(d) = min over the 3 pairs of E_{r−1}(d+e) + E_{r−1}(d−e), leaf E_0 = Σ_σ L_σ − max_x Σ_{top σ = x} L_σ with L_σ = ρ^{S_σ/2}; error = (pq)^{N/2} E_N(0)/6. It reproduces M2's exact W(3,N) at p = 2/3 for N = 5, 8, 11 (148/243, 13256/19683, 128848/177147).

(1 − P*_W(3,N))/F^N:

| N | p = 3/4 | p = 8/9 (t=2) | p = 27/28 (t=3) | p = 0.99 |
|---|---|---|---|---|
| 50 | | 0.7998 | 0.9312 | 7.97e−2 |
| 100 | 0.6761 | 0.8521 | 3.40e−2 | 7.25e−7 |
| 150 | | 0.4900 | 1.01e−4 | 1.56e−12 |
| 200 | 0.7839 | 0.1154 | 1.48e−7 | 2.33e−18 |
| 250 | | 1.55e−2 | 1.57e−10 | |
| 300 | 0.8207 | 1.53e−3 | 1.41e−13 | 3.72e−30 |
| 350 | | 1.25e−4 | | |
| 400 | 0.7494 | 9.01e−6 | | 5.48e−42 |
| 500 | | 3.79e−8 | | 8.42e−54 |
| 600 | | 1.33e−10 | | |

Local slope of log((1 − P*_W)/F^N) per game, against the gap C_{1/2}(p) − C_{1/3}(p):

| p | slope (last window) | C_{1/2} − C_{1/3} |
|---|---|---|
| 8/9 | −0.0565 (N 500→600; −0.0289, −0.0401, −0.0464, −0.0501, −0.0525, −0.0547 on earlier windows) | 0.05889 |
| 27/28 | −0.1403 (N 250→300) | 0.14384 |
| 0.99 | −0.2716, −0.2724, −0.2720 (N 200→300→400→500) | 0.26841 |
| 3/4 | ratio still O(1) at N = 400, starting to fall | 0.01667 |

So on the computable range the optimal winner error decays at the two-player rate C_{1/2}(p), not C_{1/3}(p), and (1 − P*_W)/F^N → 0 visibly (CHECKED for N ≤ 600). The C_{1/3}-mechanism is suppressed by at least e^{−134} at N = 500, p = 0.99.

LE's Lean converse (`LE.shared_winner_error_lower`, K = 3) gives 1 − P*_W(3,N) ≥ F^N·ρ^{−(1+3√(N+1))}/6, so the C_{1/3} rate must take over eventually (at p = 0.99 no later than about N ≈ 2650, where e^{−C_{1/2}N} would cross that bound).

HYPOTHESIS: 1 − P*_W(3,N) = F^N·ρ^{−Θ(√N)}. Reason: a polynomial factor cannot produce the observed suppression (N^{−k} = e^{−134} at N = 500 needs k ≈ 21), while LE's converse already has the form ρ^{−O(√N)}. Not shown: any upper bound o(F^N) for an explicit strategy.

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

- Ranking: yes. Optimal: Θ(N·F^N) (Lean). LE's min-margin rule: ~N·F^N (CHECKED numerics).
- Winner: no. Forest rule Θ(F^N) (CHECKED), min-margin rule ~N·F^N (CHECKED), optimal o(F^N) on N ≤ 600 (CHECKED) and conjecturally F^N·ρ^{−Θ(√N)} (HYPOTHESIS).

Files: `q3_k3dp.c` (`gcc -O3 -fopenmp q3_k3dp.c -lm`; `./a.out p N mode`, mode 0 ranking, 1 winner; prints N, error, error/F^N; N = 600 takes 55 s and 27 GB), `q3_forest_minmargin.py`.
