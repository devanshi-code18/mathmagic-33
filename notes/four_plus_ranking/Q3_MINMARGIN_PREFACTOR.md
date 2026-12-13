# Q3: polynomial prefactor of LE's min-margin ranking rule, K = 3, 4, 5

Status labels: CHECKED (exact computation up to the stated pruning, reproducible with `src/q3_le_mm.cpp`) or HYPOTHESIS. Nothing here is Lean.

Rule (LE's adjacent min-margin rule): keep an order π (start = identity), play the adjacent pair of π with the smallest net record of the upper over the lower player (first such pair on ties), swap the pair when its record is 0 and the lower player wins. Error at time N = P(π_N ≠ truth). Truth = identity unless stated. Forward DP over (π, all net records), states of probability < prune dropped. F_K = p^{1−1/K}q^{1/K} + q^{1−1/K}p^{1/K} = e^{−C_{1/K}(p)}, s = ρ^{1/K}.

Pruning check: values were compared between two prune levels and agree to 8+ digits wherever quoted. Where pruning starts to remove error mass, the series bends sharply downward; those windows are excluded.

## K = 3

(1 − P_LE)·F^{−N} grows linearly, and its slope equals the optimal rule's constant c = (t−1)(t³−1)/(9t²) (t = ρ^{1/3}) from `MM33Q3` (exact constant CHECKED in the Q3 notes):

| t | slope of err·F^{−N} (last window) | (t−1)(t³−1)/(9t²) |
|---|---|---|
| 3/2 | 0.058520 (N 550→600, still rising) | 0.058642 |
| 2 | 0.1944444 (N 450→500) | 0.1944444 |
| 3 | 0.6419753086 (N 350→400) | 0.6419753086 |
| 99^{1/3} (p = 0.99) | 1.8449971055 (N 280→300) | 1.8449971056 |

The start order changes only the intercept: at t = 3 all six start orders give slope 0.64198 and intercepts within 0.9 of each other. So CHECKED: at K = 3, LE's explicit rule has the same leading term c·N·F^N as the optimal rule (Bayes, uniform prior). The two differ only in the constant term.

## K = 4: d = 1 (CHECKED)

err·F_4^{−N}, its 20-step increment per game, and the local log-log slope:

| N | p = 8/9 | incr | slope | p = 0.95 | incr | slope | p = 0.99 | incr | slope |
|---|---|---|---|---|---|---|---|---|---|
| 40 | 24.46 | 0.800 | 1.53 | 66.60 | 2.151 | 1.50 | 221.09 | 6.144 | 1.17 |
| 60 | 44.17 | 0.986 | 1.46 | 105.80 | 1.960 | 1.14 | 311.94 | 4.543 | 0.85 |
| 80 | 63.75 | 0.979 | 1.28 | 137.79 | 1.599 | 0.92 | 397.71 | 4.288 | 0.84 |
| 100 | 81.62 | 0.893 | 1.11 | 165.86 | 1.403 | 0.83 | 482.98 | 4.2638 | 0.87 |
| 120 | 97.58 | 0.798 | 0.98 | 192.35 | 1.3245 | 0.81 | 568.22 | 4.2618 | 0.89 |
| 160 | 125.40 | 0.669 | 0.85 | 244.05 | 1.2883 | 0.84 | 738.68 | 4.2616 | 0.92 |
| 200 | 150.42 | 0.615 | 0.81 | 295.46 | 1.2847 | 0.86 | 909.15 | 4.2616 | 0.93 |
| 240 | | | | | | | 1079.61 | 4.2615 | 0.95 |

The increments converge to constants (p = 0.99: 4.2616 for N = 120..240; p = 0.95: 1.2845), so err ≈ F_4^N(c_4 N + i_4). The local log-log slope overshoots (1.5 near N = 40–60, the source of the earlier "d ≈ 1.4") and then approaches 1 from below. So d = 1 at K = 4.

c_4 at rational s (20-step increments, last two windows): s = 2.5: 2.233710; s = 3: 3.726141; s = 3.5: 5.585915; s = 4: 7.800619; s = 4.5: 10.3586 (±0.0012); s = 2: 1.115 (still decreasing). At s ≥ 5 the increments oscillate with period 20 and decay slowly; not converged by N = 150. No closed form found: low-degree rational fits leave residuals ~1e−5 with no recognizable coefficients.

## K = 5 (CHECKED up to N = 95; HYPOTHESIS beyond)

p = 0.99, 5-step increments of err·F_5^{−N}: 1.2717 (N 65→70), 1.2332, 1.2199, 1.2139, 1.2105 (85→90), 1.2076 (90→95). The values for N ≤ 90 agree between prune 1e−58 and 1e−68 runs. Beyond N ≈ 100 the 1e−58 run is pruning-limited.

p = 0.999 (prune 1e−100; identical to all printed digits with prune 1e−90 at N = 80..120), 5-step increments: 6.19 (N 80→85), 5.85, 5.52, 5.20, 4.91, 4.63, 4.37, 4.13 (115→120), 3.92, 3.73, 3.56, 3.41 (135→140). The successive differences shrink: −0.214, −0.192, −0.169, −0.146.

Reading: the increments are still settling. At p = 0.99 they look close to a limit near 1.2. At p = 0.999 a positive limit is likely but not established: the differences contract by a factor of about 0.87 per 5 games and are shrinking. Local log-log slopes are 0.36 (p = 0.99, N = 95) and 0.44 (p = 0.999, N = 140), fitting c·N + i with a large positive intercept i. So the earlier "d ≈ 1.9 at K = 5" was pre-asymptotic. K = 5 is consistent with d = 1 but not conclusive (HYPOTHESIS). Larger N needs a smarter state space; this DP holds about 4·10^8 states at N = 120.

## HYPOTHESIS

LE's min-margin ranking rule has prefactor exactly linear, 1 − P_LE(K,N) = Θ(N·F_K^N), for every K ≥ 3; at K = 3 its leading constant equals the optimal one.

Mechanism (heuristic, matching the K = 3 proof): one critical renewal class (rise of the adjacent margins, then one falls) feeds one self-sustaining error class (a 3-cycle on adjacent players) once. That gives exactly one free switching time and so one factor N. No second free time appears at K = 4, 5 in the data.

Code: `src/q3_le_mm.cpp` (`g++ -O3 -fopenmp`; `./le_mm K p Nmax prune every [start]`; prints N, error, error·F_K^{−N}, #states, pruned mass; 128-bit state keys, K ≤ 5).
