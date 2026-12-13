# Working notes (chronological detail). Final summary: REPORT.md

# MM33 T5: ranking structure for K >= 4

Notation: w = p/q > 1, r = games left, t = games played. P_R(K,N) = (1/K!) sum_i F[i] p^i q^(N-i) with F the
leaf-count vector of the strategy (F[i] = # result sequences whose maximum-likelihood order is consistent with i games).
A strategy is optimal at p iff it maximises G_F(w) = sum_i F[i] w^i. "Uniform at N": one strategy is optimal for
every p in (1/2,1), i.e. the upper envelope over strategies of G_F is a single polynomial.
"SD at N": one strategy maximises #(leaves with at most e upsets) for every e simultaneously (implies uniform).
d = net wins in pair order AB AC AD BC BD CD (A..D = players 0..3); D_s = (S* - S_s)/2 = upset gap of order s.

## 1. p-independence (target 1)
### K = 4: REFUTED, first failure N = 20 (CHECKED, exact over all p, two implementations)
| N | status |
|---|---|
| 1..18 | SD (one strategy optimal for every upset budget, hence every p) |
| 19 | uniform, not SD |
| 20 | p-DEPENDENT: breakpoints p = 4/5, 5/6 |
| 21 | uniform, not SD |
| 22 | p-DEPENDENT: breakpoints p = 4/5, 5/6, 17/18 (both envelope implementations, identical certified pieces) |
| 23 | p-DEPENDENT: breakpoints p = 4/5, 10/11 (lenv; certified) |
| 24..50 | p-DEPENDENT (lexicographic optima at p -> 1 and p -> 1/2 differ) |
- N = 20 envelope, F[12..20] (u* = 8..0 upsets), certified exactly (`envcert.py`):
    p <= 4/5:        208 70176 473048 356464 116256 27360 4560 480 24
    4/5 <= p <= 5/6: 208 70208 473008 356472 116256 27360 4560 480 24
    p >= 5/6:        208 70288 472912 356488 116256 27360 4560 480 24
  Differences -8 w^13 (w-1)(w-4) and -16 w^13 (w-1)(w-5). The optimum is not a polynomial in p.
- N = 22: pieces on (1,4], [4,5], [5,17], [17,inf); last switch 16 w^15 (w-1)(w-17).
- N = 23: pieces on (1,4], [4,10], [10,inf); switches 56 w^15 (w-1)(w-4) and 8 w^16 (w-1)(w-10).
- Independent scalar confirmation (`landdp.py 4 N 99:1 2:1`): best value at p = 2/3 among strategies optimal at
  p = 99/100 is below M1's optimum for every N in 22..30, e.g. N = 22: 315550662656 < 315568226304,
  N = 30: 2589001375547392 < 2589591583326208 (`runs/land/`).
- Horizon structure: with r <= 8 games left the optimal game is p-independent at every state reachable within
  N = 40 games (every state with |d|_1 + r <= 50, `kenv 4 50 96 out 0 9`); with r = 9 some states already depend on p (569 states),
  r = 10: 1427, r = 11: 7104.
- Independent scalar check, N = 20 (`landdp.py`, lexicographic two-ratio DP, values over 4!·(a+b)^20):
  optimum at p = 2/3: 32684048384 (= M1); best at 2/3 among strategies optimal at 9/10: 32683524096;
  among strategies optimal at 9/11: 32683917312. Optimum at 9/10: 2380731887815058366784; best at 9/10 among
  strategies optimal at 9/11: 2380730586379754262336. All equal the envelope pieces evaluated exactly.
- Mechanism (`divergence.py`, `/tmp/local.py` logic in NOTES): every switch is a local trade (-a, a+1, -1) of leaves
  at three consecutive upset levels, G difference -w^j (w-1)(w-a); observed a = 3 (off path, N = 14), 4, 5, 17.
  * d = (2,0,1,2,2,0) (A beat B twice, B beat C and D twice, A beat D once, A-C and C-D even; leaders ABCD, ABDC),
    11 games left: A-B gives F[5..11] = (.., 562, 940, 400, 116, 22, 2), C-D gives (.., 568, 939, 400, 116, 22, 2):
    G_CD - G_AB = -w^5 (w-1)(w-5). p > 5/6 replays A-B (margin 2), p < 5/6 plays C-D (margin 0).
  * d = (2,1,0,0,3,0) (leaders ABCD, ABDC, ACBD; CABD one upset behind), 10 games left:
    G_CD - G_BC = w^4 (w-1)(w-4): 4/5 < p < 5/6 plays C-D, p < 4/5 plays B-C.
- Off the optimal path the value is p-dependent earlier: d = (-1,-1,1,0,-1,0), 10 left (N = 14): pairs AD vs BD
  switch at p = 3/4 exactly (difference -w^6 (w-1)(w-3)); M4's four test points included p = 3/4 itself.
### K = 5: REFUTED, first failure N = 16 (CHECKED, two implementations)
| N | status |
|---|---|
| 1..14 | SD |
| 15, 17 | uniform, not SD |
| 16 | p-DEPENDENT: one breakpoint p = 5/6 (F[11..16]: 56 10000 39176 14264 1920 120 for p <= 5/6; 56 10040 39128 14272 1920 120 for p >= 5/6) |
| 18..22 | p-DEPENDENT (lex optima differ) |

## 2. Structure of optimal games (target 2)
- LOCALITY (PROVED). The value and the optimal games at (d, r) depend only on the window
  W_{r-1}(d) = {(s, D_s) : D_s <= r-1}. Proof: an order with D_s >= r gains at most r on any order while the leader
  s* loses at most r, so S_s(leaf) <= S*(d) - r <= S_{s*}(leaf) at every node below: it never changes a maximum.
- FINITE TABLES. By locality the optimal game with r games left is a function T_r(W, p) on the finite set of canonical
  windows of depth r-1, independent of N and of the history. K = 4 counts (`wcount`): r = 1: 35, r = 2: 474,
  r = 3: 3154 (saturated at |d|_1 = 20, 29), r = 4: >= 13582, r = 5: >= 43887 (still growing at |d|_1 = 35).
  So the exact characterization is: compute T_r by the DP over windows (children of a window are windows), with
  values in leaf-count vectors; T_r is p-independent for r <= 8 on all windows realised with |d|_1 + r <= 50.
- MIN-MARGIN IS NOT ENOUGH (CHECKED, two implementations each).
  K = 4: restricting play to minimum-margin games loses at the root for every N in 18..38 (p = 2/3, 3/4, 9/10, 11/21)
  and in both limits p -> 1, p -> 1/2 (N = 18..40). N = 18, p = 2/3: 3360047104 vs 3359916032 (over 4!·3^18).
  First state with no optimal min-margin game: N = 12 (B beat A three times, C beat B once, D unplayed, 8 left): the
  rematch B-C (margin 1) gives F[8..11] = (51,161,40,4); the min-margin games AD, BD, CD give (57,155,..),
  (52,160,..), (55,157,..): B-C is better for every p (`src/k4_counterexample_n12.py`). On the optimal path (N = 18): d = (-3,0,-1,-1,-3,0) (leaders CDBA, DCBA), 6 left:
  B-C gives F[10..14] = (8,40,14,2), the min-margin game C-D gives (9,39,14,2): B-C is better for EVERY p
  (`src/k4_counterexample_poly.py`, reduction-free brute force).
  K = 5: min-margin-only loses at the root for N = 10 and every N in 13..22 (p = 2/3, 9/10, 11/21, both limits).
  Smallest example, on the optimal path of N = 10: after B>A, C>B, D>B, E>B, E>C (leaders DECBA, ECDBA, EDCBA),
  5 games left: the rematch A-B gives 30 of 32 result sequences decoded within one upset, the min-margin games C-D
  and D-E give 28 (F at 8..10 consistent: AB (2,27,3), CD = DE (4,25,3)); A-B is the unique optimal game for every p
  (`src/k5_counterexample_brute.py`: values at p = 2/3 AB 17408, CD = DE = AC 16896).
  M4's "some min-margin game is always optimal" was checked only to K = 4 N <= 9, K = 5 N <= 6.
- Other local rules fail too (K = 4, root loss): "two players adjacent in some maximum-likelihood order" from N = 17;
  "separate a leader from an order at the runner-up level" from N = 19 (same four p). K = 5: from N = 13 and 17.
- INFORMATION LOWER BOUND (CHECKED). A rule optimal at every state (subgame-perfect) must read the whole relevant
  window: for p = 2/3 and every r <= 11 (p = 9/10, 11/21: r <= 9) there are states, reachable within N = 42 (34)
  games, whose windows agree up to depth r-2 but which have no common optimal game. Restricted to states reached by
  optimal play from the root of N = 40 (p = 2/3), the depth that some pair of on-path states forces is
  min(r-1, floor((t-4)/3)); a rule reading depth min(r-1, floor((t-4)/3)) suffices on that set. So no bounded window
  (no "small invariant of the near-top orders") gives an optimal rule; the required depth grows linearly in t and r.

- NEAR-MIN-MARGIN (CHECKED, `kwin ... cls 3..9`). Excess of a state = min over optimal games of (margin - min margin).
  First N (= games played + games left) at which some state needs excess e, all states with |d|_1 + r <= N:
  | K, p | e = 1 | e = 2 | e = 3 | e = 4 |
  |---|---|---|---|---|
  | 4, 2/3 (N <= 50) | 12 | 20 | 32 | 49 |
  | 4, 9/10 (N <= 38) | 12 | 18 | 30 | - |
  | 4, 11/21 (N <= 28) | 12 | 20 | - | - |
  | 5, 2/3 (N <= 21) | 10 | 18 | - | - |
  | 6, 2/3 (N <= 15) | 12 | - | - | - |
  Root (optimal play only), K = 4, p = 2/3: min-margin-only loses from N = 18, margin <= min+1 from N = 22 (also 24,
  26, 28, 30 and every N >= 30), margin <= min+2 first at N = 50, margin <= min+3 never (N <= 50).
  p = 9/10: min+1 loses from N = 20, min+2 never (N <= 38). K = 5: min+1 never loses at the root (N <= 21).
  So optimal games stay close to minimum margin, but the needed excess grows (roughly like sqrt(N) in this range),
  hence no fixed excess bound gives an optimal rule. The e = 2 state at K = 4 (N = 20) is d = (-2,-2,2,0,0,1), 13 left
  (B and C beat A twice each and are level; A beat D twice): A-D (margin 2) beats the tie-break B-C for every p; with
  11 left the same state is the p-switch state (B-C better for p < 5/6).

## 3. K = 5 and K = 6
- K = 5: p-dependent from N = 16 (exact, two implementations), SD to N = 14, min-margin fails from N = 10 (state and
  root), excess 2 needed from N = 18. Window lower bound: full window needed for r <= 5 (all states, N <= 22).
- K = 6 (`klex6`, `kwin6`: 128-bit state keys; N <= 15, 13 million states): SD for N <= 14, p-DEPENDENT at N = 15
  (p -> 1 optimum F[..] has weight 369524736 at p = 2/3, below M1's optimum 370245632). Min-margin: first state N = 12,
  root loss N = 13, 14, 15; margin <= min+1 suffices at every state (N <= 15).
- First p-dependent N: K = 3 none (proved), K = 4: 20, K = 5: 16, K = 6: 15.
- K = 5 horizon: with r <= 5 games left the optimal game is p-independent at every state with |d|_1 + r <= 22; with
  r = 6 it is not: d = (-2,-2,0,2,-2,-1,0,-2,-2,-2) (pairs AB AC AD AE BC BD BE CD CE DE): A-E gives F[2..6] =
  (2,35,20,6,1), A-B or D-E give (4,32,21,6,1); difference -w^2 (w-1)(w-2), a switch exactly at p = 2/3.
- Cross-check with M1's independent optimum at p = 2/3 (`m1cross.py`): the p -> 1 lexicographic optimum is below M1's
  optimum exactly at K = 4: N = 20, 22..50; K = 5: N = 16, 18..22; K = 6: N = 15, and equal to it at every other N.

## Programs (all exact integers)
- `src/kpoly.cpp` polynomial DP with per-state dominance classes; `src/kenv.cpp` exact envelope DP on net-win states
  (value = set of leaf-count vectors, a vector dropped only when another is >= it for all w > 1: tail-sum dominance or
  nonnegative coefficients after w = 1+t).
- `src/lenv.cpp` second envelope DP on truncated likelihood landscapes (independent code and state space).
- `src/landdp.py` scalar / lexicographic multi-ratio DP on truncated landscapes; `mm` restricts to min-margin games.
- `src/landenv.py` third envelope DP (Python, exact square-free + Sturm domination test).
- `src/klex.cpp` lexicographic optima (mode 1: p -> 1, mode 2: p -> 1/2, mode 3: per-budget maxima), optional
  min-margin restriction. `src/kwin.cpp` scalar DP at p = a/(a+b): restricted-rule root values, window analysis
  (all states or on-path). `src/envcert.py` exact certification of envelope pieces. `src/divergence.py`, `src/mmpath.py`.
Build: `python3 -m ziglang c++ -O3 -march=native -std=c++17 -o X X.cpp`.
Commands: `kenv 4 20 32 out` (env_K4.txt, root sets), `lenv 4 21`, `python3 landenv.py 4 20`,
`python3 landdp.py 4 20 9:1 2:1`, `klex 4 50 64 out 1|2|3 [mm]`, `kwin 4 38 96 out 2 1 0 [cls] [onpath]`,
`python3 envcert.py out/env_K4.txt 20 4 5`.
