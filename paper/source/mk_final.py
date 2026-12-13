import json
V = json.load(open('verified.json'))
V['version'] = 'final'
V['lean_project'] = ''  # final
STD = r"\nolinkurl{propext, Classical.choice, Quot.sound}"
AUX = r" and, for each compiled check, its own auxiliary axiom \nolinkurl{<check>._native.native_decide.ax_1_1}"
K, NAT = "kernel-checked", r"verified with compiled evaluation (\texttt{native\_decide})"
def u(*names): return ", ".join(r"\nolinkurl{%s}" % n for n in names)
def line(parts, axioms, label):
    return "; ".join(parts) + "; axioms: " + axioms + "; " + label + "."
L = {
 'atmost': line([u('NoisyTournament.isOptimal_atMost', 'exists_depth_eq', 'success_pad') + r" in \nolinkurl{AtMost.lean}"], STD, K),
 'dp': line([u('isOptimal_dp', 'isOptimalR_dp', 'isOptimalW_dp') + r" in \nolinkurl{Bellman.lean}", u('isOptimal_netDP', 'isOptimal_hDP') + r" in \nolinkurl{NetDP.lean}", u('hDP_relabel_R', 'hDP_relabel_W') + r" in \nolinkurl{Invariance.lean}"], STD, K),
 'vb': line([u('vb_R', 'vb_W') + r" in \nolinkurl{VolumeBound.lean}"], STD, K),
 'friedmanR': line([u('NoisyTournament.Tables.optR_K_N') + r" with table checks " + u('Tables.hDP_RK_0_7') + r" in \nolinkurl{Tables/R2.lean}, \dots, \nolinkurl{Tables/R6.lean}", r"checker soundness " + u('Impl.verifyRoots_sound', 'Impl.checkTables_sound') + r" in \nolinkurl{Checker.lean}"], STD + AUX, NAT),
 'friedmanW': line([u('NoisyTournament.Tables.optW_K_N') + r" with table checks " + u('Tables.hDP_WK_0_0', 'Tables.hDP_WK_1_12') + r" in \nolinkurl{Tables/W2.lean}, \dots, \nolinkurl{Tables/W7z.lean}", r"the corollary: " + u('NoisyTournament.Tables.friedmanR_exact', 'NoisyTournament.Tables.friedmanW_exact') + r" in \nolinkurl{Friedman.lean}"], STD + AUX, NAT),
 'strategies': line([r"(i) " + u('success_eq_hStratVal', 'stratVal_eq_netStratVal') + r" in \nolinkurl{StratEval.lean} (kernel-checked)", r"(ii) " + u('NoisyTournament.Strategies.stratR_K_N', 'NoisyTournament.Strategies.stratW_K_N') + r" in \nolinkurl{Strategies/R2.lean}, \dots, \nolinkurl{Strategies/W7.lean}, with " + u('Impl.successR_extract', 'Impl.successW_extract') + r" in \nolinkurl{Extract.lean}"], STD + AUX, NAT),
 'ext': line([u('NoisyTournament.Tables.Ext.optR_K_N', 'NoisyTournament.Tables.Ext.optW_K_N') + r" with table checks " + u('Tables.Ext.hDP_RK_lo_hi', 'Tables.Ext.hDP_WK_lo_hi') + r" in \nolinkurl{Tables/Ext/*.lean}"], STD + AUX, NAT),
 'k2': line([u('NoisyTournament.LB.k2_exact', 'NoisyTournament.LB.F2_closed', 'NoisyTournament.LB.k2_even_eq_odd') + r" in \nolinkurl{MM33LB/K2.lean}"], STD, K),
 'bound': line([u('NoisyTournament.LB.successR_le', 'NoisyTournament.LB.isOptimalR_bound_iff', 'NoisyTournament.LB.exists_successR_eq_iff', 'NoisyTournament.LB.two_pow_gNR_le') + r" in \nolinkurl{MM33LB/Bound.lean} ($g$ is \nolinkurl{gNR})", u('NoisyTournament.LB.gNR_eq_notes', 'nonredundant_iff') + r" in \nolinkurl{MM33LB/Closure.lean}"], STD, K),
 'gvalues': line([u('NoisyTournament.LB.GCert.gValues_2_13', 'NoisyTournament.LB.GCert.g13_eq') + r" in \nolinkurl{MM33LB/GCert/GValues.lean}", r"checker soundness " + u('checkPos_sound', 'checkNeg_sound', 'count_eq_card', 'negChunksMod_sound') + r" (kernel-checked)"], STD + AUX, NAT + r"; $g(2)$ kernel-checked"),
 'last': line([u('NoisyTournament.LB.lastGame') + r" in \nolinkurl{MM33LB/LastGame.lean}", r"integer form at $p=2/3$: " + u('hDP_W_one') + r" in \nolinkurl{LastGame.lean}"], STD, K),
 'lastR': line([u('NoisyTournament.hDP_R_one') + r" in \nolinkurl{RLastGame.lean}, with " + u('Impl.phiRFast_spec')], STD, K),
 'knockout': line([u('NoisyTournament.LB.knockout_isOptimal', 'NoisyTournament.LB.knockout') + r" in \nolinkurl{MM33LB/Knockout.lean}"], STD, K),
 'k3': line([u('MM33K3.k3_minMargin_optimal', 'MM33K3.k3_minMargin_exists', 'MM33K3.k3_isOptimalR', 'MM33K3.k3_minMargin_optimal_state') + r" in \nolinkurl{MM33LD/Thm6.lean}, with " + u('MM33K3.relaxed_opt', 'MM33K3.VT_eq_VR', 'MM33K3.true_opt')], STD, K),
 'k3exact': line([u('MM33K3.VR_Dsum') + r" in \nolinkurl{MM33LD/DProcess.lean}", u('MM33K3.optR3_poly', 'MM33K3.optR3_eq_Dsum', 'MM33K3.optR3_two_thirds'), u('MM33K3.k3_table', 'MM33K3.numer_table') + r" and \nolinkurl{MM33K3.k3R_0}, \dots, \nolinkurl{MM33K3.k3R_20} in \nolinkurl{MM33LD/Table.lean}"], STD + r" (\nolinkurl{numer_table}: \nolinkurl{propext} only)", K),
 'k3zero': line([u('MM33K3.k3_zero_loss_iff', 'MM33K3.cK_le', 'MM33K3.mid_bound') + r" in \nolinkurl{MM33LD/Threshold.lean}"], STD, K),
 'k3mono': line([u('MM33K3.optR3_strictMono', 'MM33K3.k3_optimum_strictMono') + r" in \nolinkurl{MM33LD/Mono.lean}", u('MM33K3.w3_strictMono') + r" in \nolinkurl{MM33LD/W7.lean}, with " + u('SW_step', 'exists_SW_path', 'good_leaf', 'NoisyTournament.successW_append', 'Strategy.appendGame', 'Strategy.withGuess') + r" in \nolinkurl{WBasic.lean}"], STD, K),
 'w3one': line([u('MM33K3.w3_oneGame') + r" in \nolinkurl{MM33LD/W2.lean}"], STD, K),
 'w3guess': line([r"(i) " + u('MM33K3.w3_postW_lt_iff', 'MM33K3.w3_lexGuess_better', 'MM33K3.w3_lexGuess_optimal', 'MM33K3.sum2_lt_iff') + r" in \nolinkurl{MM33LD/W3.lean}", r"(ii) " + u('MM33K3.w3_lastGame_indep', 'MM33K3.w3_optGame_key') + r" in \nolinkurl{MM33LD/W2.lean}"], STD, K),
 'w3thm4': line([u('MM33K3.w3_thm4', 'MM33K3.w3_thm4_k3') + r" in \nolinkurl{MM33LD/W4.lean}"], STD, K),
 'liarlower': line([u('MM33LC.Bridge.liar_lower') + r" in \nolinkurl{MM33LC/Bridge.lean}, with " + u('shared_sortable_iff', 'shared_sortingNumber_eq') + r", for " + u('NoisyTournament.liarNumber', 'NoisyTournament.sortingNumber')], STD, K),
 'liarS': u('MM33LC.shared_sorting_depths', 'MM33LC.shared_S3') + r", \dots{} in \nolinkurl{MM33LC/SharedSmallSort.lean}; axioms: " + STD + r", and for $K=6,7,8$ also \nolinkurl{MM33LC.v6._native.native_decide.ax_1_1} (and the same for \texttt{v7}, \texttt{v8}); kernel-checked for $K\le5$ (kernel \texttt{decide}), " + NAT + r" for $K=6,7,8$; the corollary inherits the same split.",
 'liarK3': line([u('MM33LC.liar_three') + r" in \nolinkurl{MM33LC/Three.lean}", r"second proof: " + u('MM33K3.k3_liar_upper', 'MM33K3.k3_liar_lower', 'MM33K3.k3_liarSortable_iff', 'MM33K3.k3_liarNumber') + r" in \nolinkurl{MM33LD/Liar.lean}"], STD, K),
 'liarK4': line([u('MM33LC.liar_four') + r" in \nolinkurl{MM33LC/Four.lean}, with " + u('MaskStrategy.upper', 'MaskCert.sound')], STD, K + r" (the certificate by kernel \texttt{decide})"),
 'liarK567': line([u('MM33LC.liar_exact_five_through_eight') + r" in \nolinkurl{MM33LC.lean}", u('MM33LC.liar_five_upper', 'MM33LC.liar_six_upper', 'MM33LC.liar_seven_upper') + r" in \nolinkurl{MM33LC/More.lean}", u('MM33LC.liar_eight_upper') + r" in \nolinkurl{MM33LC/EightFast.lean}"], STD + AUX + r" (e.g.\ \nolinkurl{MM33LC.cert_eight._native.native_decide.ax_1_1})", NAT),
 'explower': line([u('LE.shared_ranking_error_lower', 'LE.shared_winner_error_lower') + r" in \nolinkurl{LE/Shared.lean}"], STD, K),
 'expupperW': line([u('LE.Forest.winner_error_upper', 'LE.Forest.winner_conditional_upper', 'LE.Forest.winner') + r" in \nolinkurl{LE/ForestProof.lean}", u('LE.conditionalError_le_of_forest_records') + r" in \nolinkurl{LE/ForestTilt.lean}"], STD, K),
 'explimitW': line([u('LE.optimalWinnerSuccess_exponent', 'LE.forest_winner_exponent', 'LE.exists_optimal_winner') + r" in \nolinkurl{LE/Limit.lean}"], STD, K),
 'expupperR': line([u('LE.Ranking.ranking_error_upper', 'LE.Ranking.ranking_conditional_upper', 'LE.Ranking.ranking', 'LE.Ranking.next_consistent') + r" in \nolinkurl{LE/RankingProof.lean}", u('LE.Ranking.disjoint_excursions') + r" in \nolinkurl{LE/Excursion.lean}"], STD, K),
 'explimitR': line([u('LE.optimalRankingSuccess_exponent', 'LE.minmargin_ranking_exponent', 'LE.exists_optimal_ranking') + r" in \nolinkurl{LE/RankingLimit.lean}"], STD, K),
}
for t in V['theorems']:
    for k in ('lean', 'file', 'axioms', 'note'):
        t.pop(k, None)
    t['lean_text'] = L[t['id']]
assert set(L) == {t['id'] for t in V['theorems']}
json.dump(V, open('verified.json', 'w'), indent=1)
print('ok', len(V['theorems']))
