# THEOREMS (agent P1: four or more players, Math Magic #33 phase 2)

Built on LA's phase-1 project (model `NoisyTournaments/Defs.lean`, unchanged; LA's section follows below). Pin: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `./reproduce.sh` checks both phases; `./reproduce_LA.sh` checks only LA. Axiom snapshots: `axioms.txt` for P1 and `axioms_LA.txt` for LA.

Axioms. **kernel** = `[propext, Classical.choice, Quot.sound]`. **native** = kernel + `<thm>._native.native_decide.ax_1_1` (one compiled evaluation of a verified checker; the table builder is untrusted, soundness is the kernel-checked `*_sound` theorem).

`OptimalAtR p t` := `∀ t', successR p t' ≤ successR p t` (bridge: `optimalAtR_iff : OptimalAtR p t ↔ IsOptimalR p K N (successR p t)`).

## General machinery (kernel)

| id | English statement (as formalized) | Lean name | file |
|---|---|---|---|
| genp | Any ranking strategy `t` of horizon N, any naturals a, b with a+b ≠ 0 in a char-0 field: `successR (a/(a+b)) t = gStratVal a b t 0 / (K!·(a+b)^N)`, `gStratVal` = integer recursion (leaf `a^agree·b^disagree`, gain `a·b` when a win reduces \|d_ij\|, else 1). | `P1.success_eq_gStratVal` | P1/GenP.lean |
| lex | Lexicographic two-ratio DP `lexDP A B` (values in ℕ ×ₗ ℕ: maximise the value at p_A = a_A/(a_A+b_A), then at p_B): every strategy's pair is ≤ `lexDP`; some strategy attains it; invariant under relabelling players. | `P1.stratLex_le`, `P1.exists_stratLex_eq`, `P1.lexDP_relabel` | P1/Lex.lean |
| lexbest | If `lexDP A B N 0 = (X, Y)` then: the optimum at p_A is X/(K!(a_A+b_A)^N); some strategy optimal at p_A has success Y/(K!(a_B+b_B)^N) at p_B; every strategy optimal at p_A has success ≤ Y/(K!(a_B+b_B)^N) at p_B. | `P1.lex_best` | P1/Lex.lean |
| pdep | If moreover Y/(K!(a_B+b_B)^N) < vB with `IsOptimalR p_B K N vB`, then ¬∃ t, OptimalAtR p_A t ∧ OptimalAtR p_B t. | `P1.lex_pdep` | P1/Lex.lean |
| lexcheck | Soundness of the lexicographic table checker (`lverify`, parallel, children looked up after a run-time-checked relabelling; leaf evaluator proved equal to `lexLeaf`). | `ImplP1.lcheckTables_sound`, `ImplP1.lverify_sound`, `ImplP1.lleaf_spec` | P1/LexChecker.lean, NoisyKernelP1.lean |
| paths | For an antisymmetric net state d and a ranking strategy t of depth n: `netStratVal p t d = Σ_ω p^(M−u(ω)) (1−p)^u(ω)`, M = posPart d + n, u = cancellations along ω + disagreements of the leaf guess with the final state. | `P1.netStratVal_eq_sum_upath` | P1/Count.lean |
| dom | If `cumv t d e ≤ cumv t' d e` for all e < M (cumv = number of paths with ≤ e upsets), then netStratVal p t d ≤ netStratVal p t' d for every p ∈ [1/2,1]; strict for every p ∈ (1/2,1) if some inequality is strict. | `P1.netStratVal_le_of_cumv`, `P1.netStratVal_lt_of_cumv` | P1/Count.lean |
| cmax | `cmaxDP r d e` (max over strategies of `cumv`) bounds every strategy; `sdDP E r d` (a single strategy attains `cmaxDP r d e` for all e < E) gives such a strategy; both invariant under relabelling; `not_optimal_of_cterm`: a first game whose best profile is strictly dominated by another game's (with simultaneously dominated children) is never optimal at any p ∈ (1/2,1). | `P1.cumv_le_cmaxDP`, `P1.exists_cumv_eq_of_sdDP`, `P1.cmaxDP_relabel`, `P1.sdDP_relabel`, `P1.not_optimal_of_cterm` | P1/Count.lean |
| vcheck | Soundness of the upset-profile table checker: every entry `(v, f)` at `(r, key)` has `v[e] = cmaxDP r (toNet key) e` for e < E and `f = true → sdDP E r (toNet key)`; `vverifySD_sound` (listed roots are simultaneously dominated); `vforced_sound` (at state s0 with r+1 left, every continuation optimal at some p ∈ (1/2,1) has its first game, as an increasing pair, in the list S). | `ImplP1V.vcheckTables_sound`, `ImplP1V.vverifySD_sound`, `ImplP1V.vforced_sound` | P1/VChecker.lean, NoisyKernelP1V.lean |
| uniform | K ≥ 2: if `sdDP E N 0` with N ≤ E, there is one horizon-N strategy t with OptimalAtR p t for every p ∈ [1/2,1] (any ordered field). | `P1.uniform_of_sdDP` | P1/Uniform.lean |
| margin | Definitions: `ContOptimal p d t` (t maximises `netStratVal p · d` among continuations of the same length); T5's `margin d i j` (0 if the leaders = maximum-likelihood orders at d disagree on i vs j, else the smallest gap `disagree σ d − minDis d` of an order on the other side), `IsMinMargin d x`. | `P1.ContOptimal`, `P1.margin`, `P1.margin_def`, `P1.IsMinMargin` | P1/Uniform.lean |
| tbasis | `t`-basis profiles: `tcoef t d k = Σ_ω C(M − u(ω), k)` (coefficients of Σ_paths (1+t)^(M−u)); `netStratVal p t d = (1−p)^M Σ_{k≤M} tcoef_k (p/(1−p) − 1)^k` (p ≠ 1) and `netStratVal 1 t d = tcoef_M`; coefficientwise domination ⇒ better at every p ∈ [1/2,1]; max-coefficient DP `tmaxDP`, simultaneous domination `tsdDP`, attainment, relabelling invariance; `uniform_of_tsdDP`: if `tsdDP E N 0` with N+1 ≤ E, one horizon-N strategy is optimal at every p ∈ [1/2,1]. Strictly weaker than cumulative-profile domination (needed at K = 4, N = 19, 21). | `P1.netStratVal_eq_tcoef`, `P1.netStratVal_one_eq_tcoef`, `P1.netStratVal_le_of_tcoef`, `P1.tcoef_le_tmaxDP`, `P1.exists_tcoef_eq_of_tsdDP`, `P1.tmaxDP_relabel`, `P1.tsdDP_relabel`, `P1.uniform_of_tsdDP` | P1/TCount.lean |
| tcheck | Soundness of the `t`-basis table checker (`ImplP1T.vcheckTables_sound`, `ImplP1T.vverifySD_sound`; leaf `max_τ C(agree τ d, k)`, `chooseN_eq`). | `ImplP1T.vcheckTables_sound`, `ImplP1T.vverifySD_sound` | P1/TChecker.lean, NoisyKernelP1T.lean |

## P1(a), P1(b): p-dependence (native)

| id | English statement (as formalized) | Lean name | file | axioms |
|---|---|---|---|---|
| P1a | K = 4, N = 20: no horizon-20 ranking strategy for 4 players is optimal at both p = 2/3 and p = 9/10. | `P1.Results.K4_N20_no_common_optimal` | P1/PDepK4.lean | native (P1 lex check + LA's `hDP_R4_8_20`) |
| P1a-values | K = 4, N = 20: the optimum at 9/10 is 2380731887815058366784/(24·10^20); the best success at 2/3 among strategies optimal at 9/10 is exactly 32683524096/(24·3^20) (attained, and an upper bound), < 32684048384/(24·3^20) = optimum at 2/3. | `P1.Results.K4_N20_best_23_among_910_optimal` | P1/PDepK4.lean | native |
| P1a-rev | K = 4, N = 20: the best success at 9/10 among strategies optimal at 2/3 is exactly 2380729772982689197056/(24·10^20) < the optimum at 9/10. | `P1.Results.K4_N20_best_910_among_23_optimal` | P1/PDepK4.lean | native |
| lexK4 | `lexDP (9,1) (2,1) 20 0 = (2380731887815058366784, 32683524096)`, `lexDP (2,1) (9,1) 20 0 = (32684048384, 2380729772982689197056)` (K = 4). | `P1.Results.lexDP_K4_N20_910_23`, `..._23_910` | P1/PDepK4.lean | native |
| P1b | K = 5, N = 16: no horizon-16 ranking strategy for 5 players is optimal at both p = 2/3 and p = 9/10. | `P1.Results.K5_N16_no_common_optimal` | P1/PDepK5.lean | native (P1 lex check + LA's `hDP_R5_15_16`) |
| P1b-values | K = 5, N = 16: optimum at 9/10 = 1046466454217614848/(120·10^16); best success at 2/3 among 9/10-optimal strategies = 666386432/(120·3^16) (exact) < 666484736/(120·3^16) = optimum at 2/3. | `P1.Results.K5_N16_best_23_among_910_optimal` | P1/PDepK5.lean | native |
| P1b-rev | K = 5, N = 16: best success at 9/10 among 2/3-optimal strategies = 1046394152256275712/(120·10^16) < optimum at 9/10. | `P1.Results.K5_N16_best_910_among_23_optimal` | P1/PDepK5.lean | native |
| pdep-K4-22..26 | K = 4, each N ∈ {22,23,24,25,26}: no horizon-N ranking strategy for 4 players is optimal at both p = 2/3 and p = 9/10 (lex values below LA's optima: N=22 315558526976 < 315568226304, N=23 978155601920 < 978159271936, N=24 3027302088704 < 3027420315648, N=25 9355624710144 < 9355688148992, N=26 28877516439552 < 28878741176320, over 24·3^N). | `P1.Results.K4_N22_no_common_optimal` … `K4_N26_no_common_optimal` | P1/PDepK4Ext.lean, P1/LexK4N22..26.lean | native (P1 lex + LA's `hDP_R4_21_26`) |
| lexK5 | `lexDP (9,1) (2,1) 16 0 = (1046466454217614848, 666386432)`, `lexDP (2,1) (9,1) 16 0 = (666484736, 1046394152256275712)` (K = 5). | `P1.Results.lexDP_K5_N16_910_23`, `..._23_910` | P1/LexK5A.lean, P1/LexK5B.lean | native |

## P1(b) uniformity, P1(c) min-margin (native)

| id | English statement (as formalized) | Lean name | file | axioms |
|---|---|---|---|---|
| P1b-unif4 | K = 4: for every N ≤ 18 there is one horizon-N ranking strategy for 4 players optimal at every real p ∈ [1/2,1]. | `P1.Results.K4_uniform` | P1/UniformK4.lean | native (`sdDP_K4`) |
| P1b-unif5 | K = 5: for every N ≤ 14 there is one horizon-N ranking strategy for 5 players optimal at every real p ∈ [1/2,1]. | `P1.Results.K5_uniform` | P1/UniformK5.lean | native (`sdDP_K5`) |
| P1b-unif19 | K = 4, N = 19: one horizon-19 ranking strategy for 4 players is optimal at every real p ∈ [1/2,1] (cumulative profile not simultaneously dominated at 19; `t`-basis coefficients are). | `P1.Results.K4_N19_uniform` | P1/UniformK4N19.lean | native (`tsdDP_K4_N19`) |
| P1b-unif≤19 | K = 4: for every N ≤ 19 one horizon-N strategy is optimal at every real p ∈ [1/2,1]. | `P1.Results.K4_uniform_le19` | P1/UniformK4N19.lean | native (`sdDP_K4`, `tsdDP_K4_N19`) |
| unif-K4-21 | K = 4, N = 21: one horizon-21 strategy is optimal at every real p ∈ [1/2,1]. | `P1.Results.K4_N21_uniform` | P1/UniformK4N21.lean | native |
| unif-K5-15 | K = 5, N = 15: one horizon-15 strategy is optimal at every real p ∈ [1/2,1]. | `P1.Results.K5_N15_uniform` | P1/UniformK5N15.lean | native |
| unif-K5-17 | K = 5, N = 17: one horizon-17 strategy is optimal at every real p ∈ [1/2,1]. | `P1.Results.K5_N17_uniform` | P1/UniformK5N17.lean | native |
| P1c-K5 | K = 5, state d5 after B>A, C>B, D>B, E>B, E>C (A..E = 0..4), 5 games left: for every real p ∈ (1/2,1), every `ContOptimal p d5 t` has first game A-B (`sortPair (firstPair t) = (0,1)`). | `P1.Results.K5_N10_forced_AB` | P1/MinMargin.lean | native (`forced_K5`) |
| P1c-K5-mm | The min-margin games at d5 are exactly C-D and D-E; hence every optimal continuation (any p ∈ (1/2,1)) starts with a game that is not of minimum margin. | `P1.Results.K5_N10_minMargin`, `P1.Results.K5_N10_not_minMargin` | P1/MinMargin.lean | native |
| P1c-K5-global | Full horizon N = 10: every horizon-10 strategy `graft5 t X1..X5` (opens B-A, C-B, D-B, E-B, E-C along the results B>A, C>B, D>B, E>B, E>C, then t) that is OptimalAtR p for some real p ∈ (1/2,1) plays A-B next, not a min-margin game. | `P1.Results.K5_N10_global` | P1/MinMargin.lean | native |
| P1c-K4 | K = 4, state d4 after B>A three times and C>B (D unplayed), 8 games left: for every real p ∈ (1/2,1), every `ContOptimal p d4 t` has first game B-C; the min-margin games at d4 are exactly A-D, B-D, C-D; so no optimal continuation starts with a min-margin game. | `P1.Results.K4_N12_forced_BC`, `K4_N12_minMargin`, `K4_N12_not_minMargin` | P1/MinMargin.lean | native |
| P1c-K4-global | Full horizon N = 12: every horizon-12 strategy `graft4 t X1..X4` (opens B-A, B-A, B-A, C-B along B>A ×3, C>B, then t) that is OptimalAtR p for some real p ∈ (1/2,1) plays B-C next, not a min-margin game. | `P1.Results.K4_N12_global` | P1/MinMargin.lean | native |

Profiles at the two states (number of the 2^r continuations decoded within e upsets of the state's leader, e = 0,1,2,..): K = 5 d5: A-B (3,30,32), A-C (3,28,32), A-D (3,26,32), A-E (3,23,32), B-C (3,23,32), B-D (3,21,32), B-E (3,19,32), C-D (3,28,32), C-E (3,22,32), D-E (3,28,32). K = 4 d4: A-B (4,44,166,254,256), A-C (4,44,188,256), A-D (4,44,199,256), B-C (4,44,205,256), B-D (4,44,204,256), C-D (4,44,201,256). Resources: UniformK4 10 s / 7.4 GB, UniformK5 47 s / 9.0 GB, UniformK4N19 10 s / 7.4 GB, UniformK4N21 14 s / 7.7 GB, UniformK5N15 68 s / 9.8 GB, UniformK5N17 230 s / 16.2 GB, MinMargin 34 s, LexK4N22..26 16-45 s / ≤ 8.1 GB each.

Summary of uniformity in p (ranking, every p ∈ [1/2,1]) now in Lean: K = 4 for every N ≤ 19 and N = 21; p-dependent (2/3 vs 9/10) at N = 20, 22..26. K = 5 for N ≤ 15 and N = 17; p-dependent at N = 16. Matches T5's table.

## P1(d): locality lemma (kernel, any K, any p ∈ [1/2,1))

Notation: `gap d σ = disagree σ d − minDis d` (T5's D_σ, upset gap of order σ behind the leaders); `window d r σ = some (gap d σ)` if gap d σ < r, else `none` (the window W_{r−1}(d)); `reguess t f` = t with leaf guesses replaced (same games); `psiV p t d = Σ_ω ((1−p)/p)^(gap d g(ω) + upsets of g(ω) on ω)`.

| id | English statement (as formalized) | Lean name | file |
|---|---|---|---|
| step | Antisymmetric d, i ≠ j, any order σ: cnc d i j + disagree σ (addNet d i j) = disagree σ d + [i is not better than j in σ]. | `P1.cnc_add_disagree` | P1/Locality.lean |
| pathid | upath t d ω = disagree (leaf guess of ω) d + (games on ω won by the worse player in that guess). | `P1.upath_eq` | P1/Locality.lean |
| leader | For a leader σ* of d (disagree σ* d = minDis d) and p ≠ 0: netStratVal p t d = netLik p σ* d · p^r · psiV p t d. | `P1.netStratVal_eq_leader` | P1/Locality.lean |
| locpsi | If window d r = window d' r and 1/2 ≤ p ≤ 1: for every strategy t with r games left there is f with psiV p t d ≤ psiV p (reguess t f) d'. | `P1.locality_psi` | P1/Locality.lean |
| P1d | **Locality.** Antisymmetric d, d' with window d r = window d' r, 1/2 ≤ p < 1, leaders σ*, σ'*: (i) every ContOptimal p d t gives ContOptimal p d' (reguess t f) for some f (same games); (ii) any optimal continuations t at d and t' at d' have netStratVal p t d/(netLik p σ* d · p^r) = netStratVal p t' d'/(netLik p σ'* d' · p^r); (iii) for every game x the existence of an optimal continuation starting with x is the same at d and d'. | `P1.locality` | P1/Locality.lean |
| P1d-games | With n+1 games left and window d (n+1) = window d' (n+1): ∀ x, (∃ t, ContOptimal p d t ∧ firstPair t = x) ↔ (∃ t, ContOptimal p d' t ∧ firstPair t = x). | `P1.locality_firstGames` | P1/Locality.lean |

Resources for P1(a)/(b) (this FaaS node, 174 cores): K = 4 lex runs 5 s each (21 levels, 162,874 canonical leaf states); K = 5 lex runs ~2 min each, 9.3 GB RSS (2,901,569 canonical leaf states).

---

# THEOREMS (agent LA: foundations + tables)

Pin: Lean v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build: `lake build` (the executable kernel `NoisyKernel.lean`, core Lean + Std only, is compiled to native code via `precompileModules`). Reproduce everything: `./reproduce.sh`.

Model: `NoisyTournaments/Defs.lean`. Players `Fin K`; true order `σ : Equiv.Perm (Fin K)` (player ↦ rank, 0 best), uniform; better player wins w.p. `p`; strategies = decision trees of depth exactly `N` (`Strategy K α N`); `success correct p t = (1/K!) Σ_σ Σ_ω P(ω|σ) [correct]`; `IsOptimal(R/W) p K N v` := every strategy ≤ v and some strategy = v.

Axioms. **std** = `[propext, Classical.choice, Quot.sound]` (kernel-checked proof). **native** = std + one auxiliary axiom `<theorem>._native.native_decide.ax_1_1` (Lean 4.36's record of a `native_decide` step = compiled evaluation). Full `#print axioms` output: `axioms_LA.txt` (audit source: `scripts/Axioms.lean`, generated by `scripts/gen_axioms.py`).

Trust base of the native results: each table theorem is `verifyRoots(Par)_sound` (kernel-checked) applied to one `native_decide` fact `verifyRoots(Par) K base baseVal canonFn T vals = true`, where `T` is built by an untrusted (unverified) builder. Soundness never depends on the builder; it depends on Lean's compiler/runtime evaluating the checker (`NoisyKernel.lean`, ~350 lines of core Lean + `Std.HashMap`, compiled to native code) faithfully. `Task.spawn` is used for parallelism; it is definitionally pure (`checkTablesPar_eq`).

## Structure theorems (kernel proofs, std axioms)

| id | English statement (as formalized) | Lean name | file |
|---|---|---|---|
| dp | General p in any field, any objective (guess type α with predicate `correct`), K ≥ 2, horizon exactly N: the optimum over all adaptive strategies is (1/K!)·dp N 0, dp the win-count Bellman recursion (leaf: best guess of Σ_σ [correct]·likelihood; node: max over games {i,j} of the sum over both outcomes). | `isOptimal_dp`, `isOptimalR_dp`, `isOptimalW_dp` | Bellman.lean |
| dp | General p ∈ [0,1] (ordered field), K ≥ 2: optimum = (1/K!)·netDP N 0, DP over net-result states d_ij = #(i beat j) − #(j beat i), gain p(1−p) when a win reduces \|d_ij\|, else 1. | `isOptimal_netDP` | NetDP.lean |
| dp | p = 2/3, K ≥ 2: optimum = hDP N 0 / (K!·3^N), integer DP over net-result states (leaf max_g Σ_{σ correct} 2^{agree σ d}, agree = Σ_{a above b} max(d_ab,0); gains 2/1). | `isOptimal_hDP` | NetDP.lean |
| dp | hDP is invariant under relabelling the players (R and W). | `hDP_relabel_R`, `hDP_relabel_W` | Invariance.lean |
| vb | Volume bound, general p ∈ [1/2,1], every horizon-N strategy: success_R ≤ (1/K!)·topSum(p, K!, N, 2^N) and success_W ≤ ((K−1)!/K!)·topSum(p, K, N, 2^N), topSum(p,c,N,m) = sum of the m largest entries of {p^{N−j}(1−p)^j with multiplicity c·C(N,j)} (greedy formula). | `vb_R`, `vb_W` | VolumeBound.lean |
| last | Last-game lemma (W, integer form, p = 2/3, K ≥ 2): for an antisymmetric net state with one game left, hDP W 1 d = max_{y≠y'} (2 Z_y + max(Z_y, 2 Z_y')), Z_y = Σ_{σ: y on top} 2^{agree σ d} (leader vs runner-up is optimal). | `hDP_W_one` | LastGame.lean |
| atmost | K ≥ 2, any p, any objective: padding a leaf with a dummy game keeps success, so every strategy of depth M ≤ N has a depth-N strategy with the same success; hence `IsOptimal … N v` implies v is also the optimum over all strategies of depth at most N. | `isOptimal_atMost`, `exists_depth_eq`, `success_pad` | AtMost.lean |
| lastR | Last-game lemma (R, integer form, p = 2/3, K ≥ 2): for an antisymmetric net state with one game left, hDP R 1 d = max_{τ≠τ'} (2 w_τ + max(w_τ, 2 w_τ')), w_τ = 2^{agree τ d} (separate the two most likely orders). | `hDP_R_one` | RLastGame.lean |
| streval | Exact value of any fixed strategy, p = 2/3: success t = hStratVal t 0 / (K!·3^N) (integer recursion over the tree); general-p net form `stratVal_eq_netStratVal`. | `success_eq_hStratVal` | StratEval.lean |
| checker | Soundness of the table checker: if `verifyRoots` (or the parallel `verifyRootsPar`) accepts tables T and a list of (N, v), then hDP N 0 = v for each pair. Entries are re-verified against the DP recursion; children are looked up after a relabelling that is checked at run time to be a permutation; base evaluators are proved equal to the spec (`leafR_eq`, `leafW_eq`, `leafRFast_spec`, `phiFast_spec`). | `Impl.verifyRoots_sound`, `Impl.verifyRootsPar_sound`, `Impl.checkTables_sound` | Checker.lean, Fast.lean |
| strategy | An explicit strategy read off the tables (`extractR`/`extractW`) has success equal to (its integer value)/(K!·3^N) whenever the checker `checkStratsR/W` accepts. | `Impl.successR_extract`, `Impl.successW_extract` | Extract.lean |

## Tables (native)

Per entry: `NoisyTournament.Tables.opt{R|W}_K_N : IsOptimal{R|W} (2/3 : ℚ) K N (a/b)` (exact optimum over all adaptive horizon-N strategies), derived from the table check `hDP_{R|W}K_lo_hi` + `isOptimal_hDP`. All of Friedman's 118 entries equal his published values; summary theorems `NoisyTournament.Tables.friedmanR_exact : ∀ e ∈ friedmanR, IsOptimalR (2/3 : ℚ) e.1 e.2.1 e.2.2` and `friedmanW_exact` (Friedman.lean; `friedmanR`/`friedmanW` = his published tables, 40 + 78 entries).

| objective | K | verified N | table check | file |
|---|---|---|---|---|
| R | 2,3,4,5,6 | 0..7 (all 40 Friedman entries) | `hDP_RK_0_7` | Tables/RK.lean |
| W | 2,3,4,5,6,7 | 0 (base r = 0) and 1..12 (base r = 1 via last-game lemma) | `hDP_WK_0_0`, `hDP_WK_1_12` | Tables/WKz.lean, Tables/WK.lean |

Explicit optimal strategies (native): `NoisyTournament.Strategies.strat{R|W}_K_N : success{R|W} (2/3 : ℚ) (extract{R|W} K _ tables{R|W}K N) = a/b` for every Friedman entry (R K=2..6 N=0..7; W K=2..7 N=0..12), files Strategies/{R|W}K.lean. The tree is a concrete `Strategy` term in actual player labels; its value is computed exactly by `hStratValA` (proved equal to `success` by `hStratValA_eq` + `success_eq_hStratVal`).

## Extension beyond Friedman's range (native)

Per entry `NoisyTournament.Tables.Ext.opt{R|W}_K_N : IsOptimal{R|W} (2/3 : ℚ) K N (a/b)`, table checks `Tables.Ext.hDP_{R|W}K_lo_hi`, files Tables/Ext/*.lean. Exactly the ranges in `ext_ranges.txt` (this bundle: R K=2 N≤79, K=3 N≤100, K=4 N≤40, K=5 N≤18, K=6 N≤14, K=7 N≤13; W K=2 N≤60, K=3 N≤62, K=4 N≤40, K=5 N≤19, K=6 N≤15, K=7 N≤13, K=8 N≤12). Extension tables with base r = 1 use the last-game lemmas (`hDP_W_one`, `hDP_R_one`). Values agree with M1 (R) and M3 (W).

## Agent P4 additions

See `THEOREMS_P4.md` (new general theorems: compact checker, strategy decoder, state volume bound,
branch-and-bound checker; VB-attainment cells; extension tables), `ext_ranges.txt` (LA's lines, then
P4's) and `axioms_p4.txt` (`#print axioms` for every P4 theorem; LA's are in `axioms.txt`).
