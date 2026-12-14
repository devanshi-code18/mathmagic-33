# Q4 phase 5: evolved heuristics (work in progress)

## (1) VB-attaining trees for R(9,22), R(10,25): `computation/bounds/q4/evo.c`, `evo/evo_ga*.py`
Program = move-ordering policy: among the games that keep the volume bound additive, play the one maximizing
sum_k w_k F_k (features: child chip-weight slacks, A0 balance, distance-0 density, one-ply lookahead, leader-order
adjacency, current net score, level pair, noise); top BEAMW games tried at the top BEAMTOP levels; at r <= R0 games left
the exact tightness search decides; `EVO_REP=d` re-solves failed nodes with r <= R0 + d exactly under a node budget.
Score = leaf mass under failed nodes / 2^N (exact; 0 = a VB-attaining tree, written in the P4 `.dat` format and summed).
Sanity: the plain balance program attains VB on R(9,21) and R(10,24) (score 0).
Best scores so far (lower is better): R(9,22) 0.184 (with repair), R(10,25) 0.0757.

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
