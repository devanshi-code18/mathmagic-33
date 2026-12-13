import NoisyTournaments.P1.PDepK4
import NoisyTournaments.P1.PDepK5
import NoisyTournaments.P1.Count
import NoisyTournaments.P1.UniformK4
import NoisyTournaments.P1.UniformK5
import NoisyTournaments.P1.MinMargin
import NoisyTournaments.P1.Locality
import NoisyTournaments.P1.UniformK4N19
import NoisyTournaments.P1.UniformK4N21
import NoisyTournaments.P1.UniformK5N15
import NoisyTournaments.P1.UniformK5N17
import NoisyTournaments.P1.PDepK4Ext

#print axioms NoisyTournament.P1.success_eq_gStratVal
#print axioms NoisyTournament.P1.stratLex_le
#print axioms NoisyTournament.P1.exists_stratLex_eq
#print axioms NoisyTournament.P1.lexDP_relabel
#print axioms NoisyTournament.P1.lex_best
#print axioms NoisyTournament.P1.lex_pdep
#print axioms NoisyTournament.ImplP1.lcheckTables_sound
#print axioms NoisyTournament.ImplP1.lverify_sound
#print axioms NoisyTournament.ImplP1.lleaf_spec
#print axioms NoisyTournament.P1.Results.lexDP_K4_N20_910_23
#print axioms NoisyTournament.P1.Results.lexDP_K4_N20_23_910
#print axioms NoisyTournament.P1.Results.K4_N20_no_common_optimal
#print axioms NoisyTournament.P1.Results.K4_N20_best_23_among_910_optimal
#print axioms NoisyTournament.P1.Results.K4_N20_best_910_among_23_optimal
#print axioms NoisyTournament.P1.Results.lexDP_K5_N16_910_23
#print axioms NoisyTournament.P1.Results.lexDP_K5_N16_23_910
#print axioms NoisyTournament.P1.Results.K5_N16_no_common_optimal
#print axioms NoisyTournament.P1.Results.K5_N16_best_23_among_910_optimal
#print axioms NoisyTournament.P1.Results.K5_N16_best_910_among_23_optimal
#print axioms NoisyTournament.P1.netStratVal_eq_sum_upath
#print axioms NoisyTournament.P1.netStratVal_le_of_cumv
#print axioms NoisyTournament.P1.netStratVal_lt_of_cumv
#print axioms NoisyTournament.P1.cumv_le_cmaxDP
#print axioms NoisyTournament.P1.exists_cumv_eq_of_sdDP
#print axioms NoisyTournament.P1.not_optimal_of_cterm
#print axioms NoisyTournament.P1.cmaxDP_relabel
#print axioms NoisyTournament.P1.sdDP_relabel
#print axioms NoisyTournament.ImplP1V.vcheckTables_sound
#print axioms NoisyTournament.ImplP1V.vverifySD_sound
#print axioms NoisyTournament.ImplP1V.vforced_sound
#print axioms NoisyTournament.P1.uniform_of_sdDP
#print axioms NoisyTournament.P1.Results.sdDP_K4
#print axioms NoisyTournament.P1.Results.K4_uniform
#print axioms NoisyTournament.P1.Results.sdDP_K5
#print axioms NoisyTournament.P1.Results.K5_uniform
#print axioms NoisyTournament.P1.Results.K5_N10_forced_AB
#print axioms NoisyTournament.P1.Results.K5_N10_minMargin
#print axioms NoisyTournament.P1.Results.K5_N10_not_minMargin
#print axioms NoisyTournament.P1.Results.K5_N10_global
#print axioms NoisyTournament.P1.Results.K4_N12_forced_BC
#print axioms NoisyTournament.P1.Results.K4_N12_minMargin
#print axioms NoisyTournament.P1.Results.K4_N12_not_minMargin
#print axioms NoisyTournament.P1.Results.K4_N12_global
#print axioms NoisyTournament.P1.cnc_add_disagree
#print axioms NoisyTournament.P1.upath_eq
#print axioms NoisyTournament.P1.netStratVal_eq_leader
#print axioms NoisyTournament.P1.locality_psi
#print axioms NoisyTournament.P1.locality
#print axioms NoisyTournament.P1.locality_firstGames
#print axioms NoisyTournament.P1.netStratVal_eq_tcoef
#print axioms NoisyTournament.P1.netStratVal_one_eq_tcoef
#print axioms NoisyTournament.P1.netStratVal_le_of_tcoef
#print axioms NoisyTournament.P1.tcoef_le_tmaxDP
#print axioms NoisyTournament.P1.exists_tcoef_eq_of_tsdDP
#print axioms NoisyTournament.P1.tmaxDP_relabel
#print axioms NoisyTournament.P1.tsdDP_relabel
#print axioms NoisyTournament.P1.uniform_of_tsdDP
#print axioms NoisyTournament.ImplP1T.vcheckTables_sound
#print axioms NoisyTournament.ImplP1T.vverifySD_sound
#print axioms NoisyTournament.P1.Results.tsdDP_K4_N19
#print axioms NoisyTournament.P1.Results.K4_N19_uniform
#print axioms NoisyTournament.P1.Results.K4_uniform_le19
#print axioms NoisyTournament.P1.Results.K4_N21_uniform
#print axioms NoisyTournament.P1.Results.K5_N15_uniform
#print axioms NoisyTournament.P1.Results.K5_N17_uniform
#print axioms NoisyTournament.P1.Results.K4_N22_no_common_optimal
#print axioms NoisyTournament.P1.Results.K4_N23_no_common_optimal
#print axioms NoisyTournament.P1.Results.K4_N24_no_common_optimal
#print axioms NoisyTournament.P1.Results.K4_N25_no_common_optimal
#print axioms NoisyTournament.P1.Results.K4_N26_no_common_optimal
#print axioms NoisyTournament.P1.optimalAtR_iff
#print axioms NoisyTournament.P1.margin_def
