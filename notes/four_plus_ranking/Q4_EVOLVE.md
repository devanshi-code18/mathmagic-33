# Q4 phase 5: evolved heuristics (work in progress)

## (1) VB-attaining trees for R(9,22), R(10,25): `computation/bounds/q4/evo.c`, `evo/evo_ga*.py`
Program = move-ordering policy: among the games that keep the volume bound additive, play the one maximizing
sum_k w_k F_k (features: child chip-weight slacks, A0 balance, distance-0 density, one-ply lookahead, leader-order
adjacency, current net score, level pair, noise); top BEAMW games tried at the top BEAMTOP levels; at r <= R0 games left
the exact tightness search decides; `EVO_REP=d` re-solves failed nodes with r <= R0 + d exactly under a node budget.
Score = leaf mass under failed nodes / 2^N (exact; 0 = a VB-attaining tree, written in the P4 `.dat` format and summed).
Sanity: the plain balance program attains VB on R(9,21) and R(10,24) (score 0).
Shared exact memo (`EVO_MEMO_IN/OUT`): tightness of (canonical state, r) does not depend on N, so exact results of every
evaluation (and of the solved cells R(9,21), R(10,24)) are pooled across the population (about 20x faster re-evaluation).
Best scores so far (lower is better): R(9,22) 0.169, R(10,25) 0.0229 (2.3% of the leaf mass under failed nodes).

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

### V (open)
V-evolution (`vevo.py`, `vevo2.py`, W fixed) plateaus at total LP slack 7e-6 (p = 0.99) and 9e-6 (s = 3) on depths
24..49: the residual is spread over generic bulk states where W is tiny, i.e. the evolved V terms are not exactly
bulk-harmonic. Next: vocabulary in natural coordinates (s^{m_1} and s^{3 m_1} times functions of the other five scores,
tie/zero indicators), which is bulk-harmonic by construction.
