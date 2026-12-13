# Referee report: Q3, K = 3 ranking prefactor (Theorems U and L)

Source: artifact [id removed] (K3_PREFACTOR.md, version with §4 Theorem L). Lean source: public repo devanshi-code18/mathmagic-33, lean/three_players, commit ce399b3. Own code only (Python, exact rationals): q3check.py, thmL.py, between.py, lb.py, lb2.py.

**Overall: Theorem U SOUND, Theorem L SOUND. So 1 − P*_R(3,N) = Θ(N·e^{−N C_{1/3}(p)}) for every p in (1/2,1).** One notation clash (the symbol ε is used twice in §4) is the only change needed.

## Theorem U

| item | verdict | evidence |
|---|---|---|
| (1) error identity (1/6)E_y ≤ 1 − P* ≤ (5/6)E_y | SOUND | Lean: `optR3 p N = (1/6)·VT(ψN p N) N 0` (Thm6.lean); `optR3_eq_Dsum` gives (1/6)·Σ over `DLeaves N 0` of ψN(l.a). `DLeaves` steps by sD = (+,−,−) and `cn` = sorted absolute values, exactly Q3's D-process; `ψN p N T = p^N((1−p)/p)^{(N−T)/2}` = Q3's ψ_N on the leaf range. Axioms: propext, Classical.choice, Quot.sound. Conservation: f_{n+1}(a+1) + f_{n+1}(a−1) = f_n(a) for every a ≥ 0, and each coordinate moves by ±1 with opposite signs in the two children, so Σ_leaves Σ_six ψ = 6. Checked exactly: total = 6, the five-term sum = 1 − P*, and both inequalities, for N ≤ 100 at t ∈ {11/10, 3/2, 2, 3, 5}. Independent: the D-process sum equals my optimal ranking DP over net records for N ≤ 30 at p = 2/3 and 27/35. |
| (2) Lyapunov functions | SOUND | All seven types re-derived by hand. **V:** exact at triple and δ1-top; K̃V − V = (t−1)t^H at bottom, (t−1)t^{H−3}/(t+1) at reset, (t−1)/(t(t+1)) at (2,2,0); each ≤ (t−1)W. **W:** triple ⇔ t²+1 ≥ 2t; bottom ⇔ λ ≥ F₀ (equality); reset ⇔ t^{H−1} ≥ t, i.e. H ≥ 2; δ1-top ⇔ t+2 ≥ (t+2)t^{1−H}, i.e. H ≥ 1; (2,2,0) ⇔ F₁ ≥ t(2t+1)/(t²−1). Bulk and y = 1 types are harmonic. The type list is exhaustive given δ ∈ {0,1} (invariant re-derived and checked). Exact check on all reachable states to depth 50 (364 states) and depth 400 (20,401), t ∈ {1001/1000, 11/10, 3/2, 2, 3, 5, 10, 100}: 0 failures of K̃W ≤ W, K̃V ≤ V + (t−1)W, tV ≥ 1, or the δ invariant. |
| (3) backward induction A_n ≤ F^n(tV + t(t−1)nW) | SOUND | Children of s ≠ 0 are ≠ 0 (child 2 has y ≥ 1); tV ≥ 1; the root's two children are (1,1,1), each with weight p; V(1,1,1) = 1, W(1,1,1) = W₁. |
| (4) bound vs exact 1 − P* | holds | N ≤ 100 at p = 1331/2331, 27/35, 8/9, 27/28, 125/126 (t = 11/10, 3/2, 2, 3, 5): max of (1 − P*)/bound = 0.773, 0.385, 0.238, 0.141, 0.081. Also N ≤ 200 at t = 3/2, 2 and N ≤ 320 at t = 3. |

## Theorem L

| item | verdict | evidence |
|---|---|---|
| (1) V subharmonic; μ_T(V) ≥ 1 + (t−1)Σ_s μ_s(t^H 1{y=0}) | SOUND | μ_{s+1}(f) = μ_s(K̃f) telescopes. K̃V ≥ V everywhere, including the root: 2t²/(1+t) > 1. |
| (2) Doob transform by U = t^{H−2y}; Φ = t^{−k}; top and bottom visit counts | SOUND | K̃U = U at bulk, y = 1, reset and bottom; K̃U = (2t/(1+t))U at triple, δ1-top, (2,2,0) and root (re-derived). P̂ transitions as stated. Φ: martingale at bulk types, drops (1−1/t)/2 at triples and 1−1/t at δ1-top/(2,2,0), rises (t−1)t^{−H}/(t+1) at bottom. H never decreases and leaves level h at a bottom visit with probability t/(1+t). Hence E Σ_bottom t^{−H} ≤ (1+t)/(t(t−1)) and E[#tops] ≤ (1+1/t)/((1−1/t)/2) = 2(t+1)/(t−1). The y-drift balance gives E[#bottom in 1..T−1] ≥ ((t−1)/(2t))(T−1) − 3(t+1)/(2t) (re-derived). Exact P̂ computation to T = 200 at t = 11/10, 3/2, 3: E[#tops] = 14.8, 6.15, 2.66, within bounds 42, 10, 4. The bottom-visit bound and μ_T(V) ≥ a₁T − a₀ hold at every T ≤ 200. |
| (3) Doob transform by V; Λ = θ^k ζ | SOUND | P^V transitions re-derived. Drift of Λ re-derived: bulk δ0 and y = 1 give γ; bulk δ1 gives the ε-term factor (tη/θ + θ/η)/(1+t) < 1 since θ/η ∈ (1,t); reset needs ε(γ' − η/(2θ)) ≥ (θ+1/θ)/2 − γ'; bottom ⇔ θ ≥ t−1; tops ≤ θ(1+ε) = b. The ε recipe is well defined because γ' > 1/2 > η/(2θ): for t ≥ 3, θ > t−1 gives γ > (t−1)/(t+1) ≥ 1/2; for t < 3, γ ≥ 2√t/(1+t) > 0.86. Exact check, all 511 reachable states to depth 60, with Q3's θ and a midpoint η, at t ∈ {11/10, 3/2, 2, 5/2, 3, 5, 10}: 0 failures; max P^VΛ/Λ (k ≥ 1) equals γ' (0.9992 … 0.9791). Claim F^{−n}A_n(s) ≥ t^{−M}V(s)g_n(s) checked exactly for every (s, n) with depth ≤ 40, n ≤ 40, t ∈ {3/2, 3}, M ∈ {2, 5, 10}: 0 failures. The inductive step (case split on the sign of g_{n+1}, B_{n+1} = B_n + bγ'^n) is correct. |
| (4) Chapman–Kolmogorov at T = εN | SOUND | k ≤ H ≤ T at time T. With ε log θ ≤ (1−ε) log(1/γ')/2, the term γ'^{N−T}θ^T(1+ε_ζ)/θ^M → 0, so g_{N−T} ≥ 1/2 and μ_N(1) ≥ (t^{−M}/2)μ_T(V). **Notation clash:** the ε here is not the ε in ζ; rename one of them (e.g. κ = T/N). |

## Numeric sandwich, N ≤ 200

Explicit constants from the proof, with M minimal such that b/((1−γ')θ^M) ≤ 1/4 and ε_T = log(1/γ')/(2 log θ + log(1/γ')):

| t | p | upper bound holds | M | ε_T | lower bound applies from N₀ | lower bound holds | min_N (1 − P*)/(N F^N) |
|---|---|---|---|---|---|---|---|
| 3/2 | 27/35 | 200/200 | 27 | 0.032 | 158 | 43/43 | 0.042 |
| 2 | 8/9 | 200/200 | 13 | 0.048 | 148 | 53/53 | 0.137 |
| 3 | 27/28 | 320/320 | 7 | 0.024 | 256 | 65/65 | 0.359 |

The explicit lower constant is weak (factor t^{−M}/12), as expected; min (1 − P*)/(N F^N) stays bounded away from 0.

## Constant c = (t−1)(t³−1)/(9t²) (CHECKED claim): sanity check

(1 − P*)/F^N − cN converges, confirming slope c:
- t = 2: −3.88889 (stable to 5 digits from N = 300).
- t = 3: −5.61728 (from N = 200).
- t = 5: −10.60889 (from N = 100).
- t = 3/2: −3.07, −3.21 at N = 300, 400 (approaching geometrically).
- t = 11/10: increments over successive 250-step blocks shrink by ×0.888 (0.256 at N = 250, −1.681 at N = 2000; limit ≈ −3.2). Slow geometric convergence near t = 1.

Note: c₀ < 0 for t ≥ 3/2. So "1 − P* ≥ c N F^N for all N" with this asymptotic c is false (it fails at 78–98 of the first 100 N for t = 3/2..5). Theorem L as now stated, with an unspecified c(p) and N ≥ N₀, is correct. The earlier wording "for N ≥ 1" also holds with c(p) = min_N ratio (above).
