# Referee report: Q4 milestone 1 (notes/Q4_THEORY.md)

Source: bundle 1480630840147469, commit 96120af. Own code only (Python, exact rationals): q4lib.py (volume bound, obstruction windows, a generic exact K-player DP for R and W, first-order DPs) and checkAB.py.

## Verdicts

| item | verdict |
|---|---|
| Theorem C (volume-bound obstruction) | SOUND |
| Windows and complete VB sets | CONFIRMED for K = 3..6 and for K = 7 at N ≤ 18. R(7,20) and K = 8, N = 16..19 rest on Q4/M5 searches I did not re-run. |
| Theorem A (p → 1) | SOUND |
| Theorem B (p → 1/2) | SOUND |
| "two top net scores" fails from N = 3 for K ≥ 4 (and from N = 5 for K = 3) | CONFIRMED |

## Theorem C

Proof check:
- Each leaf decodes one order and contributes one pair (decoded s, leaf) of value 2^{N−u}/3^N.
- For fixed s, the leaves at u upsets number C(N,u). So the strategy picks 2^N distinct elements of the strategy-independent multiset {2^{N−j}, multiplicity K!C(N,j)}. Hence P ≤ VB.
- Equality needs the chosen value multiset to equal the top-2^N multiset. All entries with j ≤ e lie in the top 2^N: strictly above the cut if K!Σ_{i≤e}C(N,i) < 2^N, exactly the top set if equal. So equality needs every pair (s, leaf) with ≤ e upsets to be chosen.
- That means every leaf within e upsets of s decodes s, and no leaf is within e of two orders. The strategy then corrects e lies, so N ≥ N_K(e) ≥ Ke + S(K) (Lean liar_lower).
- The same argument works at any p.

Asymptotic part: if K!Σ_{i≤⌈N/K⌉}C(N,i) ≤ 2^N then e ≥ ⌈N/K⌉, so Ke ≥ N and the cell is obstructed. The entropy bound Σ_{i≤m}C(N,i) ≤ 2^{N H(m/N)} (m ≤ N/2) with H increasing on [0, 1/2] gives this once N(1 − H(1/K + 1/N)) ≥ log₂K!. I checked this holds for every N in [200, 5200) for K = 3..10, and the condition only gets easier as N grows.

Windows: my own computation for N < 200 reproduces Q4's lists exactly. The non-obstructed N are:
- K = 3: 1–7, 9, 10, 12
- K = 4: 1–7, 9, 10, 13
- K = 5: 1–10, 12, 13
- K = 6: 1–13, 16
- K = 7: 1–16, 20
- K = 8: 1–19
- K = 9: 1–23
- K = 10: 1–26

Spot checks against the M1 exact tables (independent of Q4's code): P* = VB exactly at
- K = 3: {0–4, 6}
- K = 4: {0–7, 9}
- K = 5: {0–9}
- K = 6: {0–12}
- K = 7: {0–11, 13, 14, 15}

No cell has P* > VB, and no obstructed cell attains VB. Ranges checked: K = 3, 4 for N ≤ 45; K = 5 N ≤ 33; K = 6 N ≤ 22; K = 7 N ≤ 18. Since the windows lie inside these ranges for K ≤ 6, the sets for K = 3..6 are complete.

Remaining cells:
- K = 7: N = 20 is the only window cell beyond M1's range. It rests on Q4's VB-tightness search (returns 0). It is consistent with counting (e = 1 and N = N_7(1) = 20, so obstruction does not apply), but I did not re-run that search.
- K = 8, N ≤ 14: equal by the Lean ceiling theorem, since 2^N ≤ 8! and g(8) = 14.
- K = 8, N = 15: below VB, which follows independently from g(8) = 14, because VB(8,15) = (2p)^15/8! is the ceiling.
- K = 8, N = 16–18 (equal) and N = 19 (below): rest on M5's results and were not re-checked here.
- K = 8, N = 20–23: obstructed by Theorem C (e = 1, N_8(1) = 24).

## Theorem A

Proof check:
- Upper bound: a strategy correcting e lies fails only if there are more than e upsets. Upsets are i.i.d. Bernoulli(q) whatever the adaptive schedule. So the error is at most P(Bin(N,q) > e) ≤ q^{e+1}Σ_{u>e}C(N,u).
- Lower bound: since N < N_K(e+1), every strategy fails at some (s, ω) with u ≤ e+1 upsets. P(ω|s) = p^{N−u}q^u ≥ p^{N−e−1}q^{e+1} because (p/q)^{e+1−u} ≥ 1. Then p ≥ 1/2 gives 1 − P ≥ 2^{−N}q^{e+1}/K!.
- Last claim (optimal strategies at p/q > 2^N correct e lies): K!(1+x)^N P = Σ_u F_u x^{N−u}, with nonnegative integer F_u summing to 2^N. For x > 2^N the lexicographically larger (F₀, F₁, …) wins. An e-correcting strategy has F_u = K!C(N,u), the maximum, for every u ≤ e.

Numeric check with my exact DP at q = 10⁻³ and 10⁻⁴ (K = 3, N ≤ 12; K = 4, N ≤ 9), with e = ⌊(N − S(K))/K⌋:
- Both bounds hold in every case.
- K!(1−P*)/q^{e+1} converges as q → 0 (e.g. K = 3: N = 3 → 16, N = 6 → 68, N = 9 → 270; K = 4: N = 5 → 112, N = 9 → 592). So the order is exactly q^{e+1}.

## Theorem B

Proof check:
- p^a q^{N−a} = 2^{−N}(1 + ε(2a − N) + O(ε²)), and 2a_s − N = S_s(d).
- For W: Σ_{s with top x} S_s = (K−1)!·net_x, because averaging over the (K−1)! orders of the other players cancels every pair not involving x.
- The leaf maximum is linear to first order, since the O(ε²) terms are bounded uniformly over the finitely many leaves and strategies.
- For R: max_s S_s = N − 2u_min, and u_min depends only on d.
- The consequences (optimal strategies near 1/2 maximise the first-order coefficient; dP*_W/dp at 1/2+ = (2/K)M_K(N)) follow because there are finitely many strategies.

Numeric check: the exact P*_W and P*_R at p = (1+ε)/2, ε = 10⁻⁴ and 10⁻⁶, against first-order maxima computed by my own DPs (net-vector DP for W; net-record DP for E[max_s S_s] for R), for K = 3 with N ≤ 7 and K = 4 with N ≤ 6:
- K·(P*_W − 1/K)/ε → M_W.
- K!·(P*_R − 1/K!)/ε → M_R.

Agreement is to about 10⁻⁵ at ε = 10⁻⁶, e.g. K = 4, N = 6: M_W = 43/16, M_R = 19/4.

M_K(N) from my DP:
- K = 4: 0, 1, 3/2, 2, 9/4, 5/2, 43/16, 23/8, 195/64, 103/32, 433/128 (N = 0..10). This matches Q4's values for N ≤ 7.
- K = 8, N ≤ 8: 0, 1, 3/2, 2, 9/4, 5/2, 11/4, 3, 13/4. This matches Q4's "K ≥ N+1" sequence.

Greedy rule "play the two highest net scores": I gave greedy every tie-break allowed by the rule and took the best value among them. It is strictly below M_K(N) for N ≥ 3 with K = 4, 5, 6, 8, and for N ≥ 5 with K = 3; it is optimal for smaller N. At K = 4, N = 3 the optimum 2 comes from the knockout (A–B, C–D, winners), which greedy cannot play.

## Notes
- Theorem C and Theorem A hold at every p, not only at p = 2/3.
- The complete VB sets for K = 7 at N = 20 and K = 8 at N = 16..19 depend on searches (Q4 mm vbt; M5) that I did not reproduce.
