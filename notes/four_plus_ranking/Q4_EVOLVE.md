# Q4 phase 5: evolved heuristics (final status, 2026-12-14)

## (1) VB-attaining trees for R(9,22), R(10,25): `computation/bounds/q4/evo.c`, `evo/evo_ga*.py`
Program = move-ordering policy: among the games that keep the volume bound additive, play the one maximizing
sum_k w_k F_k (features: child chip-weight slacks, A0 balance, distance-0 density, one-ply lookahead, leader-order
adjacency, current net score, level pair, noise); top BEAMW games tried at the top BEAMTOP levels; at r <= R0 games left
the exact tightness search decides; `EVO_REP=d` re-solves failed nodes with r <= R0 + d exactly under a node budget.
Score = leaf mass under failed nodes / 2^N (exact; 0 = a VB-attaining tree, written in the P4 `.dat` format and summed).
Sanity: the plain balance program attains VB on R(9,21) and R(10,24) (score 0).
Shared exact memo (`EVO_MEMO_IN/OUT`): tightness of (canonical state, r) does not depend on N, so exact results of every
evaluation (and of the solved cells R(9,21), R(10,24)) are pooled across the population (about 20x faster re-evaluation).
Result: no VB-attaining tree. Best programs (`evo/best_R_9_22.json`, `evo/best_R_10_25.json`): failed leaf mass
R(10,25) 0.0229 (unchanged over the last 3 generations, about 200 evaluations of 20-40 min each, shared memo 6.1M states),
R(9,22) 0.169. Long exact-repair runs of the best R(10,25) programs (repair depth up to 6, budgets up to 3M nodes) ended at
0.036-0.040. The failing subtrees are proven non-tight at depth <= R0 + repair, so a fix must change choices higher in
the tree; move-ordering evolution alone did not get there. Both cells stay open.

## (2) K = 4 Lyapunov pair on LE's runner-up chain: `notes/four_plus_ranking/q4_lyap/`
`lyap4.cpp` builds the chain (pi-relative scores, min adjacent pair, leftmost on ties; weight p if S_2 rises, else q,
normalized by F), exports it, and computes B_n = Kt^n 1. Exact facts found (s = (p/q)^{1/4}, g_k = (S_1 - S_k)/2, so
g_2 = minimum adjacent score):
- B_n(root) increments settle at p = 0.99 (229.79 per game), are still drifting at p = 0.9 and 0.75 through n = 150.
- s^{4 g_2 - S_1} = s^{S_1 - 2 S_2} is exactly harmonic at every state except the zero states (S_1 = S_2), where Kt
  multiplies it by up to 2 s^2/(s^2+1).
- In the bulk (unique minimum adjacent pair) s^{a g_2 + f(g_3, g_4, ...)} with g_3, g_4 fixed is harmonic iff a = 1, 3
  (V-type) and s^{a g_2 - S_1} iff a = 2, 4 (W-type); tie and triple-tie states give explicit one-step ratios.
- W-search (LP over s^{a g_2 + b(g_3-g_2) + c(g_4-g_3) + d(g_6-g_4) + e(g_8-g_6) - S_1} x tie/zero indicators):
  superharmonic up to an elastic slack of 3e-5 on depths 32..57 (p = 0.99); the residual sits on the balanced family
  [m, k, 0, m, 0, m] (all adjacent scores equal, b_03 = b_13 = 0).
- V-search: pure powers in g_2, g_3, g_4 cannot cancel the tie and triple-tie defects (the two cancellation conditions
  multiply to a factor 1.005 > 1 at p = 0.99); open.

### Natural coordinates (CHECKED on all states of depth 6..59, s = 2 and s = 3)
In pi-relative scores every non-identity order inverts an adjacent pair, so g_2 = m_1 = the minimum adjacent score and
S_2 = S_1 - 2 m_1. A bulk step (unique minimum adjacent pair, m_1 > 0) changes only that score: up with weight q/F,
down with weight p/F. Hence s^{a m_1} f(other five scores) is harmonic in the bulk iff a in {1, 3}. Exact one-step
ratios Kt phi / phi at the boundaries (r(s) = 2 s^2/(s^2+1), t(s) = s^2(s+1)/(s^2+1)):
| phi | bulk | tie m_1 = m_2 > 0 | zero m_1 = 0 |
|---|---|---|---|
| W_0 = s^{4 m_1 - S_1} | 1 | 1 | r(s) |
| s^{m_1} | 1 | t(s) | 0.2..2.8 (s = 3) |
| s^{3 m_1} | 1 | 2.8 (s = 3) | 1.8..3.6 (s = 3) |
(at a tie both children have weight p/F: the other minimum pair keeps S_2 rising either way).
So W_0 is harmonic everywhere except the zero states, and (numerically) W_0 matches the limit increment
b = lim (B_{n+1} - B_n) up to lower-order corrections (log_s b fit: 0.84 m_1 - 1.87 (m_2-m_1) - 0.96 (m_3-m_2) - 0.77 y,
W_0 exponent: m_1 - 2 (m_2-m_1) - (m_3-m_2) - y).

### W (CHECKED, exact rational arithmetic at s = 3)
`q4_lyap/W_s3_exact.json`: 13 terms s^{a g_2 + sum_k c_k g_k - S_1} times gap-equality indicators, rational coefficients.
At s = 3 (p = 81/82) it satisfies Kt W <= W - s^{3 g_2 - S_1} and W >= s^{4 g_2 - S_1} on every reachable state of
depth 24..99 (1,228,612 states), exact rational check (`wmargin.py`). It came out of the W-evolution loop (`wevo.py`).
Same loop at s = 2: residual slack 1.5e-7 on depths 12..49 (not yet exact); at s = 1.5: slack 0.5 (no W yet).

### V: closed-form tie solution and the obstruction
Reduced problem: V should satisfy Kt V <= V + lam W with V >= 1. Findings (s = (p/q)^{1/4}, p/F = s^3/(s^2+1),
q/F = 1/(s(s^2+1)), m_1 <= m_2 <= m_3 the sorted adjacent scores, t(s) = s^2 (s+1)/(s^2+1)):
1. PROVED (algebra), CHECKED (chain, s = 2, 3, all states of depth 4..59): s^{a m_1 + b m_2 + c m_3} is harmonic at
   bulk states iff a in {1, 3}; at a tie m_1 = m_2 < m_3 both children carry weight p/F and the one-step factor is
   (p/F)(s^b + s^{-a}); at a triple tie m_1 = m_2 = m_3 it is (p/F)(s^c + s^{-a}).
2. Closed-form tie solution (PROVED, CHECKED): V_1 = s^{m_1} + ((s^2+s+1)/s) s^{3 m_1 - 2 m_2} is exactly harmonic at
   every reachable state with m_1 >= 1 except the triple ties (B/A = (t-1)/(1 - t/s^2) = (s^2+s+1)/s; 13/3 at s = 3,
   7/2 at s = 2). At triple ties Kt V_1 / V_1 = 1 + s(s^3-1)/((s^2+1)(s+1)) (2.95 at s = 3, 29/15 at s = 2); at zero
   states (m_1 = 0) the ratio ranges over 0.2..14.5 (s = 3).
3. No finite combination of pure exponentials s^{a m_1 + b m_2 + c m_3} (b, c in {-3,...,1}), also not with polynomial
   factors m_2^i (m_3 - m_2)^j of degree <= 2, is >= 1 and harmonic at bulk, tie and triple-tie states with m_1 >= 2
   (CHECKED: LP infeasible on the box m_3 <= 20 at s = 3 (degrees 0, 1, 2) and s = 1.5 (degree 2); the s = 2 degree-2
   LP solution is a box artifact and fails on m_3 <= 32). `q4_lyap/tri*.py`.
4. Obstruction (PROVED, given the W class): every W found here (and W_0) is <= C s^{4 m_1 - S_1}, since all terms are
   s^{a g_2 + sum c_k g_k - S_1} with a <= 4, c_k <= 0. At a triple tie s^{4 m_1 - S_1} = s^{m - Y} (Y = sum of the three
   nonadjacent scores); at a zero state it is s^{-S_1}. So V must be exactly harmonic at triple ties with large Y and at
   zero states with large S_1, where the down-move swaps the pair and turns the nonadjacent scores next to it into
   adjacent ones. By 2 and 3 this cannot be done with exponential (or exponential-polynomial) terms in the sorted
   adjacent scores alone; V needs genuine dependence on the swap/relabel structure, i.e. on the positional
   nonadjacent scores next to the minimum pair. That is where the K = 4 upper bound (a) remains open.
5. V-evolution (sorted-g vocabulary, W fixed) plateaued at total LP slack 3e-6 (p = 0.99) and 5e-6 (s = 3) on depths
   24..49; a natural-coordinate LP (bulk-harmonic family, 768 terms) did not finish within the memory/time limits.
