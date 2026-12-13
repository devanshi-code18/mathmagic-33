# MM33 T5 final report: ranking structure for K >= 4

Notation: p > 1/2 win probability, q = 1-p, w = p/q > 1, r = games left, t = games played, N = t + r.
P_R(K,N) = (1/K!) sum_i F[i] p^i q^(N-i), F = leaf-count vector of a strategy (F[i] = # result sequences whose
maximum-likelihood order is consistent with i games). A strategy is optimal at p iff it maximises G_F(w) = sum F[i] w^i.
Uniform at N: one strategy is optimal for every p in (1/2,1) (the upper envelope of all G_F is one polynomial).
SD at N: one strategy maximises #(sequences decoded within e upsets) for every e simultaneously (implies uniform).
d = net wins, pair order AB AC AD BC BD CD (K = 4), D_s = (S* - S_s)/2 = upset gap of order s behind the leader.
Margin of a pair = 0 if it splits the leaders, else min D_s over orders on the other side; min-margin = M4's rule.

## PROVED
1. Locality. The value and the optimal games at (d, r) depend only on the window W_{r-1}(d) = {(s, D_s) : D_s <= r-1}.
   Proof: an order with D_s >= r gains at most r on the leader s* while s* loses at most r, so at every node below
   S_s <= S*(d) - r <= S_{s*}; it never changes a maximum, hence no leaf weight and no comparison of moves.
   Consequence: the optimal game with r games left is a function T_r(W, p) on a finite set of canonical windows,
   independent of N and of the history; children of windows are windows, so T_r is computed by a DP over windows.
2. Envelope reduction. P*(p) = (p q)^(N/2)·max over a finite set of polynomials; uniform at N iff one candidate
   dominates all others on w > 1; p -> 1 optimum = lexicographic maximum of F from the top, p -> 1/2 optimum =
   lexicographic maximum of the Taylor coefficients at w = 1; uniform at N implies they coincide.

## CHECKED (exact integer arithmetic; "2 impl." = two independent programs agree)
### Target 1: p-independence is FALSE for K = 4 (first failure N = 20), and for K = 5, 6
| K | uniform for N in | SD for N in | first p-dependent N | p-dependent also at | breakpoints (p) |
|---|---|---|---|---|---|
| 4 | 1-19, 21 | 1-18 | 20 | 22-50 | N=20: 4/5, 5/6; N=22: 4/5, 5/6, 17/18; N=23: 4/5, 10/11 |
| 5 | 1-15, 17 | 1-14 | 16 | 18-22 | N=16: 5/6 |
| 6 | 1-14 | 1-14 | 15 | - | - |
- Sources: K = 4 N <= 22 and K = 5 N <= 17: 2 impl. (`kenv` on net-win states, `lenv` on truncated landscapes; K = 4
  N <= 20 also `landenv.py` with an exact Sturm test). Envelope pieces certified exactly (`envcert.py`); the certified
  pieces of both implementations are identical for K = 4, N = 20, 22 and K = 5, N = 16.
  K = 4 N = 23 and N >= 24, K = 5 N >= 18, K = 6: lexicographic limits differ (`klex`, `klex6`), cross-checked against
  M1's independent optimum at p = 2/3: the p -> 1 optimum is strictly below M1's optimum exactly at the listed N
  (`m1cross.py`), and the independent `landdp.py` (strategies optimal at p = 99/100, best value at 2/3) is below M1's
  optimum for K = 4, every N in 22..30.
- K = 4, N = 20 envelope, F[12..20]:
    p <= 4/5:        208 70176 473048 356464 116256 27360 4560 480 24
    4/5 <= p <= 5/6: 208 70208 473008 356472 116256 27360 4560 480 24
    p >= 5/6:        208 70288 472912 356488 116256 27360 4560 480 24
  Explicit strategies optimal at p = 2/3, 9/11, 9/10 (`strat/`) replay with M1's replay.py (and a p-parametrised copy)
  to a strictly diagonal 3x3 table; e.g. at p = 2/3 the p = 9/10 strategy scores 32683524096 vs optimum 32684048384
  (weights over 4!·3^20).
- Mechanism: every switch is a local trade (-a, a+1, -1) of leaves at three consecutive upset levels,
  G difference -w^j (w-1)(w-a); seen with a = 2 (K = 5), 3, 4, 5, 10, 17. First split on the N = 20 optimal path:
  d = (2,0,1,2,2,0), 11 left: p > 5/6 replays A-B (margin 2), p < 5/6 plays C-D (splits the two leaders).
- Horizon: K = 4: with r <= 8 left the optimal game is p-independent at every state with |d|_1 + r <= 50; r = 9 is not.
  K = 5: r <= 5 p-independent (|d|_1 + r <= 22); with 6 left d = (-2,-2,0,2,-2,-1,0,-2,-2,-2) switches at p = 2/3.
- Earliest p-dependent value anywhere in the tree (off the optimal path): K = 4, N = 14, switch at p = 3/4 exactly
  (one of M4's four test points, which is why the 4-point test saw no difference).

### Target 2: optimal games
- Min-margin is not sufficient. First state with no optimal min-margin game / first N where min-margin-only play
  loses at the root: K = 4: 12 / 18 (root loss for every N in 18..40, p = 2/3, 3/4, 9/10, 11/21 and both limits);
  K = 5: 10 / 10 (and 13..22); K = 6: 12 / 13. 2 impl. for the root losses (K = 4 N = 17..19, K = 5 N = 10).
  Hand-checkable examples (reduction-free brute force over result histories, `src/k*_counterexample*.py`):
  * K = 5, N = 10, on the optimal path: after B>A, C>B, D>B, E>B, E>C with 5 left, the rematch A-B decodes 30 of 32
    sequences within one upset, the min-margin games C-D, D-E 28; A-B is the unique optimal game for every p.
  * K = 4, N = 12: B beat A three times, C beat B once, D unplayed, 8 left: B-C (margin 1) beats every game with D
    (margin 0) for every p. On the N = 18 optimal path: leaders C, D level, 6 left: B-C beats C-D for every p.
- Other local rules fail too (K = 4 root loss): adjacent-in-some-leader from N = 17, leader-vs-runner-up from N = 19.
- Near-min-margin, with growing excess. Excess = min over optimal games of (margin - min margin).
  First N with a state needing excess e: K = 4, p = 2/3: 12, 20, 32, 49 (e = 1..4, N <= 50); p = 9/10: 12, 18, 30;
  K = 5: 10, 18; K = 6: 12. On optimal paths (K = 4, p = 2/3): excess <= 1 suffices to N = 21, <= 2 to N = 49.
  No fixed excess bound gives an optimal rule.
- Information lower bound. A rule optimal at every state must read the full window depth r-1: for p = 2/3, r <= 11
  (p = 9/10, 11/21: r <= 9; K = 5: r <= 5) there are states reachable within N = 42 (34, 22) with identical depth-(r-2)
  windows and no common optimal game. Pair witnesses for r = 2..7 re-verified by independent code
  (`verify_witness.py`). Along optimal play at N = 40 (union of optimal strategies) the forced depth is
  min(r-1, floor((t-4)/3)). With the locality lemma: the exact characterization is T_r on windows of depth r-1, and no
  smaller invariant of the near-top orders suffices. K = 4 window counts: 35, 474, 3154, >= 13582 for r = 1..4.

## HYPOTHESES
- K = 4: p-dependent for every N >= 22 (checked to 50). K = 5: every N >= 18 (checked to 22).
- The needed excess over min-margin is unbounded, growing roughly like sqrt(N).

## Programs (src/), build `python3 -m ziglang c++ -O3 -march=native -std=c++17 -o X X.cpp`
kpoly (dominance classes), kenv (envelope, net-win states; args K Nmax threads out 0 [Rstop]), lenv (envelope,
truncated landscapes; K N), landenv.py, landdp.py (scalar/lexicographic, `mm` flag), klex/klex6 (lex limits, modes
1/2/3, optional min-margin restriction), kwin/kwin6 (scalar DP at p = a/(a+b): rule classes 0 min-margin, 1 adjacent,
2 runner-up, 3+ excess, 9 excess report; window analysis; on-path flag), wcount, envcert.py, envpieces.py,
divergence.py, mmpath.py, gen_strat.py, replay_p.py, m1cross.py, verify_witness.py. Outputs in runs/.
