# Math Magic #33: M2 independent verification (report)

## Method (independent of the net-result reduction)
- State = full game-count matrix c (game-count engines `core.py`, `fast.py`) or a posterior
  likelihood vector computed by Bayes from c (`rtrunc.py` for R, `wpost.py` for W).
  P(history | order s) = 2^{a_s(c)} / 3^n, a_s = games consistent with s.
- R optimum = (1/(K! 3^N)) max over adaptive schedules of sum over leaves of max_s 2^{a_s};
  W: leaf term max_x sum_{s: top x} 2^{a_s}. All arithmetic exact (integers; float64 only
  inside BLAS for integer marginals < 2^52, checked at runtime).
- Symmetry: player relabelling (colour refinement + minimum over colour-respecting
  relabellings); R also order reversal.
- R truncation (exact): with r games left, an order with a_s <= max - r never exceeds the
  final maximum, so only the top r levels matter. Closed forms for the last 1 and 2 games:
  V1 = 2^M (3 + [>= 2 maximisers]); V2 from top-two-level counts split by each pair.
- Cross-checks: naive Fraction tree search (no memo, no symmetry); engines against each other;
  no-symmetry runs; canonical-form invariance tests; closed forms vs brute recursion;
  export -> independent evaluator round trip.

## Tools for replaying strategies
- `evaluate.py`: decision trees (JSON), exact per-true-order probability propagation.
- `dagreplay.py`: (n, d)-keyed DAG policies (M3 text format).

## Findings
- F1. Every entry of Friedman's two tables is the exact optimum (R 40/40, W 78/78). No entry
  is beaten; no entry exceeds the optimum.
- F2. R bound: P_R <= (4/3)^N / K! (each leaf weight <= 2^N), with equality iff every game is
  between players incomparable in the transitive closure of earlier results. So
  R_opt = (4/3)^N / K! exactly for N <= g(K), strictly less beyond, where g(K) = max over
  adaptive comparison strategies of the shortest path to a total order. PROVED (bound and
  characterisation); values CHECKED.
- F3. g(K) = 1, 2, 4, 6, 9, 11, 14, 18 for K = 2..9 (poset DP over posets up to
  isomorphism; class counts 2, 5, 16, 63, 318, 2045, 16999, 183231 match the known numbers).
  floor(log2 K!) = 1, 2, 4, 6, 9, 12, 15, 18. The R DP independently gives the same thresholds
  for K <= 7.
- F4. M3's last-game lemma agrees with M2's exact one-game W value on 3000 posteriors.
- F5. Replays: M1 trees R K6N7, K7N12, K7N16, K7N17, K7N18 and M3 trees W K3N20, K4N20,
  K5N18, K6N17, K7N12, K7N15-18, K8N12, K8N14-17 evaluate exactly to their claimed values;
  all 226 M3 DAG policies (all (K,N) up to K8 N12) replay exactly.

## Limits (not independently re-derived by M2)
- R K7 N17-18: only M1's DP. M1's trees achieve the claimed values (certified lower bounds).
  M2's K7 N17 run (disk frontier, 30.0M states at depth 13) was stopped at the 17:00 UTC
  deadline during its bottom pass.
- W K7 N15+, K8 N12+: only M3's DP. M3's trees and policies achieve the claimed values.
- Coverage is limited by Python speed and the 32 GiB memory cap, not by any disagreement.

## Reproduce (Python 3.12+, numpy)
    python3 rtrunc.py K N0 N1 --procs 32 [--r0 4] [--disk]   # R
    python3 wpost.py K N0 N1 --procs 24 --r0 3              # W (K<=7)
    python3 fast.py W K N0 N1 --procs 24                    # W, game-count engine
    python3 evaluate.py tree.json ; python3 dagreplay.py policy.txt
    python3 poset_check.py 9                                 # g(K)
    tests/*.py                                               # closed forms, canon, lemma
# M2 independent verification, Math Magic #33

All values exact (integer DP; posterior by Bayes from game counts; no net-result reduction).

- Friedman R: 40/40 entries equal the exact optimum; discrepancies none; not computed none.
- Friedman W: 78/78 entries equal the exact optimum; discrepancies none; not computed none.

## R: M2 vs M1

| K | N with M2 = M1 | M2-only N | M1 max N | disagreements |
|---|---|---|---|---|
| 2 | 0..79 | - | 79 | none |
| 3 | 0..79, 100, 130, 160 | - | 160 | none |
| 4 | 0..60 | - | 60 | none |
| 5 | 0..26 | - | 26 | none |
| 6 | 0..19 | - | 19 | none |
| 7 | 0..16 | - | 18 | none |

## W: M2 vs M3

| K | N with M2 = M3 | M2-only N | M3 max N | disagreements |
|---|---|---|---|---|
| 2 | 1..60 | 0 | 60 | none |
| 3 | 1..60 | 0 | 60 | none |
| 4 | 1..40 | 0 | 40 | none |
| 5 | 1..22 | 0 | 22 | none |
| 6 | 1..17 | 0 | 17 | none |
| 7 | 1..14 | 0 | 15 | none |
| 8 | 1..11 | 0 | 14 | none |

- M3 DAG policies replayed: 226, equal to M3's claims: 226.

