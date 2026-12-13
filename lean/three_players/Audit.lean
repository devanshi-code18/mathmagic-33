import MM33LD
/-! Axiom audit for every exported theorem (run: `lake env lean Audit.lean`). -/
open MM33K3
-- Theorem 6 (K = 3 ranking): min-margin policy optimal, every p in (1/2,1), every N
#print axioms k3_minMargin_optimal
#print axioms k3_minMargin_exists
#print axioms k3_isOptimalR
-- Theorem 6, state version (every state, every horizon, every nondecreasing payoff of S*)
#print axioms k3_minMargin_optimal_state
-- coordinates: Theorem 6' (relaxed 4-split model) and Theorem 6 in coordinates
#print axioms relaxed_opt
#print axioms true_opt
#print axioms VT_eq_VR
-- exact-value recursion (D-process) and the polynomial form
#print axioms VR_Dsum
#print axioms optR3_eq_Dsum
#print axioms optR3_poly
#print axioms optR3_two_thirds
-- exact values at p = 2/3 (kernel evaluation)
#print axioms k3_value_two_thirds
#print axioms numer_table
#print axioms k3_table
#print axioms k3R_0
#print axioms k3R_1
#print axioms k3R_2
#print axioms k3R_3
#print axioms k3R_4
#print axioms k3R_5
#print axioms k3R_6
#print axioms k3R_7
#print axioms k3R_8
#print axioms k3R_9
#print axioms k3R_10
#print axioms k3R_11
#print axioms k3R_12
#print axioms k3R_13
#print axioms k3R_14
#print axioms k3R_15
#print axioms k3R_16
#print axioms k3R_17
#print axioms k3R_18
#print axioms k3R_19
#print axioms k3R_20
-- zero-loss threshold
#print axioms cK_le
#print axioms k3_zero_loss_iff
#print axioms mid_bound
-- liar sorting, K = 3: Theorems 4 and 4'
#print axioms k3_liar_upper
#print axioms k3_liar_lower
#print axioms k3_liarSortable_iff
#print axioms k3_liarNumber
-- strict monotonicity in N
#print axioms optR3_strictMono
#print axioms k3_optimum_strictMono
-- K = 3 winner objective (T2 Theorems 8(a) and 7)
#print axioms w3_postW_lt_iff
#print axioms w3_lexGuess_better
#print axioms w3_lexGuess_optimal
#print axioms w3_strictMono
-- K = 3 winner: one game left (T2 Theorem 2) and Theorem 8(b)
#print axioms w3_oneGame
#print axioms w3_optGame_key
#print axioms w3_lastGame_indep
-- K = 3 winner: Theorem 4 ("A beat B k times", one game left)
#print axioms w3_thm4
#print axioms w3_thm4_k3
#print axioms Sv_finalW
#print axioms sideTop_spec
#print axioms exists_goodR_game
#print axioms sum_nGood
#print axioms Dsum_sv6
#print axioms MM33K3.SW_step
#print axioms MM33K3.exists_SW_path
#print axioms MM33K3.good_leaf
#print axioms NoisyTournament.successW_append
#print axioms NoisyTournament.Strategy.appendGame
#print axioms NoisyTournament.Strategy.withGuess
#print axioms MM33K3.sum2_lt_iff
