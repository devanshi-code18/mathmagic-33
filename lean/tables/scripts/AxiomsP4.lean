import NoisyTournaments.P4.VBStrat
import NoisyTournaments.P4.CChecker
import NoisyTournaments.P4.BBChecker
import NoisyTournaments.P4.UBChecker
import NoisyTournaments.P4.HistVB
import NoisyTournaments.P4.HistPhi
import NoisyTournaments.P4.CanonIR
import NoisyTournaments.Tables.Ext.R3_101_130
import NoisyTournaments.Tables.Ext.R3_131_160
import NoisyTournaments.P4.CTab.W4_41_61p1
import NoisyTournaments.P4.CTab.W5_20_24p0
import NoisyTournaments.P4.CTab.W5_21_25p1
import NoisyTournaments.P4.CTab.W6_16_16
import NoisyTournaments.P4.VB.InTable
import NoisyTournaments.P4.VB.R10_22
import NoisyTournaments.P4.VB.R10_23
import NoisyTournaments.P4.VB.R10_24
import NoisyTournaments.P4.VB.R7_13
import NoisyTournaments.P4.VB.R7_14
import NoisyTournaments.P4.VB.R7_15
import NoisyTournaments.P4.VB.R8_16
import NoisyTournaments.P4.VB.R8_17
import NoisyTournaments.P4.VB.R8_18
import NoisyTournaments.P4.VB.R9_19
import NoisyTournaments.P4.VB.R9_20
import NoisyTournaments.P4.VB.R9_21
import NoisyTournaments.P4.BB.R7_12
import NoisyTournaments.P4.UB.BelowVB
import NoisyTournaments.P4.UB.R6_13
import NoisyTournaments.P4.UB.R6_14
import NoisyTournaments.P4.UB.R6_15
import NoisyTournaments.P4.UB.R6_16
import NoisyTournaments.P4.UB.R6_17
import NoisyTournaments.P4.UB.R6_18
import NoisyTournaments.P4.UB.R7_12
import NoisyTournaments.P4.UB.R7_16
import NoisyTournaments.P4.UB.R7_17
import NoisyTournaments.P4.UB.R8_15
import NoisyTournaments.P4.UBD.R10_26
import NoisyTournaments.P4.UBD.R7_20
import NoisyTournaments.P4.UBD.R8_19
import NoisyTournaments.P4.UBD.R9_23
import NoisyTournaments.P4.UBD.R9_23h

#print axioms NoisyTournament.Impl.sum_agree_eq_hsum
#print axioms NoisyTournament.Impl.vbHist_eq
#print axioms NoisyTournament.Impl.vbHist_ge
#print axioms NoisyTournament.Impl.phiRHist_eq
#print axioms NoisyTournament.Impl.phiRHist_spec
#print axioms NoisyTournament.Impl.canonIR_spec
#print axioms NoisyTournament.Impl.verifyU_sound
#print axioms NoisyTournament.Impl.isOptimalR_of_ub
#print axioms NoisyTournament.Impl.verifyBB_sound
#print axioms NoisyTournament.Impl.vbNat_ge
#print axioms NoisyTournament.hDP_R_le_vbGreedy
#print axioms NoisyTournament.exists_vbset
#print axioms NoisyTournament.sum_le_vbGreedy
#print axioms NoisyTournament.Impl.verifyRootsC_sound
#print axioms NoisyTournament.Impl.successR_decodeR
#print axioms NoisyTournament.Impl.isOptimalR_of_vb
#print axioms NoisyTournament.Impl.vbR_value
#print axioms NoisyTournament.Impl.topSum_two_thirds
#print axioms NoisyTournament.Impl.hStratValAPar_eq
#print axioms NoisyTournament.Impl.canonSig_spec
#print axioms NoisyTournament.Impl.stepC_good
#print axioms NoisyTournament.Tables.Ext.hDP_R3_101_130
#print axioms NoisyTournament.Tables.Ext.optR_3_101
#print axioms NoisyTournament.Tables.Ext.optR_3_102
#print axioms NoisyTournament.Tables.Ext.optR_3_103
#print axioms NoisyTournament.Tables.Ext.optR_3_104
#print axioms NoisyTournament.Tables.Ext.optR_3_105
#print axioms NoisyTournament.Tables.Ext.optR_3_106
#print axioms NoisyTournament.Tables.Ext.optR_3_107
#print axioms NoisyTournament.Tables.Ext.optR_3_108
#print axioms NoisyTournament.Tables.Ext.optR_3_109
#print axioms NoisyTournament.Tables.Ext.optR_3_110
#print axioms NoisyTournament.Tables.Ext.optR_3_111
#print axioms NoisyTournament.Tables.Ext.optR_3_112
#print axioms NoisyTournament.Tables.Ext.optR_3_113
#print axioms NoisyTournament.Tables.Ext.optR_3_114
#print axioms NoisyTournament.Tables.Ext.optR_3_115
#print axioms NoisyTournament.Tables.Ext.optR_3_116
#print axioms NoisyTournament.Tables.Ext.optR_3_117
#print axioms NoisyTournament.Tables.Ext.optR_3_118
#print axioms NoisyTournament.Tables.Ext.optR_3_119
#print axioms NoisyTournament.Tables.Ext.optR_3_120
#print axioms NoisyTournament.Tables.Ext.optR_3_121
#print axioms NoisyTournament.Tables.Ext.optR_3_122
#print axioms NoisyTournament.Tables.Ext.optR_3_123
#print axioms NoisyTournament.Tables.Ext.optR_3_124
#print axioms NoisyTournament.Tables.Ext.optR_3_125
#print axioms NoisyTournament.Tables.Ext.optR_3_126
#print axioms NoisyTournament.Tables.Ext.optR_3_127
#print axioms NoisyTournament.Tables.Ext.optR_3_128
#print axioms NoisyTournament.Tables.Ext.optR_3_129
#print axioms NoisyTournament.Tables.Ext.optR_3_130
#print axioms NoisyTournament.Tables.Ext.hDP_R3_131_160
#print axioms NoisyTournament.Tables.Ext.optR_3_131
#print axioms NoisyTournament.Tables.Ext.optR_3_132
#print axioms NoisyTournament.Tables.Ext.optR_3_133
#print axioms NoisyTournament.Tables.Ext.optR_3_134
#print axioms NoisyTournament.Tables.Ext.optR_3_135
#print axioms NoisyTournament.Tables.Ext.optR_3_136
#print axioms NoisyTournament.Tables.Ext.optR_3_137
#print axioms NoisyTournament.Tables.Ext.optR_3_138
#print axioms NoisyTournament.Tables.Ext.optR_3_139
#print axioms NoisyTournament.Tables.Ext.optR_3_140
#print axioms NoisyTournament.Tables.Ext.optR_3_141
#print axioms NoisyTournament.Tables.Ext.optR_3_142
#print axioms NoisyTournament.Tables.Ext.optR_3_143
#print axioms NoisyTournament.Tables.Ext.optR_3_144
#print axioms NoisyTournament.Tables.Ext.optR_3_145
#print axioms NoisyTournament.Tables.Ext.optR_3_146
#print axioms NoisyTournament.Tables.Ext.optR_3_147
#print axioms NoisyTournament.Tables.Ext.optR_3_148
#print axioms NoisyTournament.Tables.Ext.optR_3_149
#print axioms NoisyTournament.Tables.Ext.optR_3_150
#print axioms NoisyTournament.Tables.Ext.optR_3_151
#print axioms NoisyTournament.Tables.Ext.optR_3_152
#print axioms NoisyTournament.Tables.Ext.optR_3_153
#print axioms NoisyTournament.Tables.Ext.optR_3_154
#print axioms NoisyTournament.Tables.Ext.optR_3_155
#print axioms NoisyTournament.Tables.Ext.optR_3_156
#print axioms NoisyTournament.Tables.Ext.optR_3_157
#print axioms NoisyTournament.Tables.Ext.optR_3_158
#print axioms NoisyTournament.Tables.Ext.optR_3_159
#print axioms NoisyTournament.Tables.Ext.optR_3_160
#print axioms NoisyTournament.P4.CTab.checkW4_41_61p1
#print axioms NoisyTournament.P4.CTab.hDP_W4_41_61p1
#print axioms NoisyTournament.P4.CTab.optW_4_41
#print axioms NoisyTournament.P4.CTab.optW_4_43
#print axioms NoisyTournament.P4.CTab.optW_4_45
#print axioms NoisyTournament.P4.CTab.optW_4_47
#print axioms NoisyTournament.P4.CTab.optW_4_49
#print axioms NoisyTournament.P4.CTab.optW_4_51
#print axioms NoisyTournament.P4.CTab.optW_4_53
#print axioms NoisyTournament.P4.CTab.optW_4_55
#print axioms NoisyTournament.P4.CTab.optW_4_57
#print axioms NoisyTournament.P4.CTab.optW_4_59
#print axioms NoisyTournament.P4.CTab.optW_4_61
#print axioms NoisyTournament.P4.CTab.checkW5_20_24p0
#print axioms NoisyTournament.P4.CTab.hDP_W5_20_24p0
#print axioms NoisyTournament.P4.CTab.optW_5_20
#print axioms NoisyTournament.P4.CTab.optW_5_22
#print axioms NoisyTournament.P4.CTab.optW_5_24
#print axioms NoisyTournament.P4.CTab.checkW5_21_25p1
#print axioms NoisyTournament.P4.CTab.hDP_W5_21_25p1
#print axioms NoisyTournament.P4.CTab.optW_5_21
#print axioms NoisyTournament.P4.CTab.optW_5_23
#print axioms NoisyTournament.P4.CTab.optW_5_25
#print axioms NoisyTournament.P4.CTab.checkW6_16_16
#print axioms NoisyTournament.P4.CTab.hDP_W6_16_16
#print axioms NoisyTournament.P4.CTab.optW_6_16
#print axioms NoisyTournament.P4.VB.vbR6_10
#print axioms NoisyTournament.P4.VB.vbAttainedR_6_10
#print axioms NoisyTournament.P4.VB.vbR6_11
#print axioms NoisyTournament.P4.VB.vbAttainedR_6_11
#print axioms NoisyTournament.P4.VB.vbR6_12
#print axioms NoisyTournament.P4.VB.vbAttainedR_6_12
#print axioms NoisyTournament.P4.VB.valR10_22
#print axioms NoisyTournament.P4.VB.vbR10_22
#print axioms NoisyTournament.P4.VB.successR10_22
#print axioms NoisyTournament.P4.VB.optR_10_22
#print axioms NoisyTournament.P4.VB.vbAttainedR_10_22
#print axioms NoisyTournament.P4.VB.valR10_23
#print axioms NoisyTournament.P4.VB.vbR10_23
#print axioms NoisyTournament.P4.VB.successR10_23
#print axioms NoisyTournament.P4.VB.optR_10_23
#print axioms NoisyTournament.P4.VB.vbAttainedR_10_23
#print axioms NoisyTournament.P4.VB.valR10_24
#print axioms NoisyTournament.P4.VB.vbR10_24
#print axioms NoisyTournament.P4.VB.successR10_24
#print axioms NoisyTournament.P4.VB.optR_10_24
#print axioms NoisyTournament.P4.VB.vbAttainedR_10_24
#print axioms NoisyTournament.P4.VB.valR7_13
#print axioms NoisyTournament.P4.VB.vbR7_13
#print axioms NoisyTournament.P4.VB.successR7_13
#print axioms NoisyTournament.P4.VB.optR_7_13
#print axioms NoisyTournament.P4.VB.vbAttainedR_7_13
#print axioms NoisyTournament.P4.VB.valR7_14
#print axioms NoisyTournament.P4.VB.vbR7_14
#print axioms NoisyTournament.P4.VB.successR7_14
#print axioms NoisyTournament.P4.VB.optR_7_14
#print axioms NoisyTournament.P4.VB.vbAttainedR_7_14
#print axioms NoisyTournament.P4.VB.valR7_15
#print axioms NoisyTournament.P4.VB.vbR7_15
#print axioms NoisyTournament.P4.VB.successR7_15
#print axioms NoisyTournament.P4.VB.optR_7_15
#print axioms NoisyTournament.P4.VB.vbAttainedR_7_15
#print axioms NoisyTournament.P4.VB.valR8_16
#print axioms NoisyTournament.P4.VB.vbR8_16
#print axioms NoisyTournament.P4.VB.successR8_16
#print axioms NoisyTournament.P4.VB.optR_8_16
#print axioms NoisyTournament.P4.VB.vbAttainedR_8_16
#print axioms NoisyTournament.P4.VB.valR8_17
#print axioms NoisyTournament.P4.VB.vbR8_17
#print axioms NoisyTournament.P4.VB.successR8_17
#print axioms NoisyTournament.P4.VB.optR_8_17
#print axioms NoisyTournament.P4.VB.vbAttainedR_8_17
#print axioms NoisyTournament.P4.VB.valR8_18
#print axioms NoisyTournament.P4.VB.vbR8_18
#print axioms NoisyTournament.P4.VB.successR8_18
#print axioms NoisyTournament.P4.VB.optR_8_18
#print axioms NoisyTournament.P4.VB.vbAttainedR_8_18
#print axioms NoisyTournament.P4.VB.valR9_19
#print axioms NoisyTournament.P4.VB.vbR9_19
#print axioms NoisyTournament.P4.VB.successR9_19
#print axioms NoisyTournament.P4.VB.optR_9_19
#print axioms NoisyTournament.P4.VB.vbAttainedR_9_19
#print axioms NoisyTournament.P4.VB.valR9_20
#print axioms NoisyTournament.P4.VB.vbR9_20
#print axioms NoisyTournament.P4.VB.successR9_20
#print axioms NoisyTournament.P4.VB.optR_9_20
#print axioms NoisyTournament.P4.VB.vbAttainedR_9_20
#print axioms NoisyTournament.P4.VB.valR9_21
#print axioms NoisyTournament.P4.VB.vbR9_21
#print axioms NoisyTournament.P4.VB.successR9_21
#print axioms NoisyTournament.P4.VB.optR_9_21
#print axioms NoisyTournament.P4.VB.vbAttainedR_9_21
#print axioms NoisyTournament.P4.BB.checkR7_12
#print axioms NoisyTournament.P4.BB.hDP_R7_12
#print axioms NoisyTournament.P4.BB.optR_7_12
#print axioms NoisyTournament.P4.UB.belowVB_R_6_13
#print axioms NoisyTournament.P4.UB.belowVB_R_6_14
#print axioms NoisyTournament.P4.UB.belowVB_R_6_15
#print axioms NoisyTournament.P4.UB.belowVB_R_6_16
#print axioms NoisyTournament.P4.UB.belowVB_R_6_17
#print axioms NoisyTournament.P4.UB.belowVB_R_6_18
#print axioms NoisyTournament.P4.UB.belowVB_R_7_12
#print axioms NoisyTournament.P4.UB.belowVB_R_7_16
#print axioms NoisyTournament.P4.UB.belowVB_R_7_17
#print axioms NoisyTournament.P4.UB.belowVB_R_8_15
#print axioms NoisyTournament.P4.UB.checkR6_13
#print axioms NoisyTournament.P4.UB.hubR6_13
#print axioms NoisyTournament.P4.UB.valR6_13
#print axioms NoisyTournament.P4.UB.optR_6_13
#print axioms NoisyTournament.P4.UB.checkR6_14
#print axioms NoisyTournament.P4.UB.hubR6_14
#print axioms NoisyTournament.P4.UB.valR6_14
#print axioms NoisyTournament.P4.UB.optR_6_14
#print axioms NoisyTournament.P4.UB.checkR6_15
#print axioms NoisyTournament.P4.UB.hubR6_15
#print axioms NoisyTournament.P4.UB.valR6_15
#print axioms NoisyTournament.P4.UB.optR_6_15
#print axioms NoisyTournament.P4.UB.checkR6_16
#print axioms NoisyTournament.P4.UB.hubR6_16
#print axioms NoisyTournament.P4.UB.valR6_16
#print axioms NoisyTournament.P4.UB.optR_6_16
#print axioms NoisyTournament.P4.UB.checkR6_17
#print axioms NoisyTournament.P4.UB.hubR6_17
#print axioms NoisyTournament.P4.UB.valR6_17
#print axioms NoisyTournament.P4.UB.optR_6_17
#print axioms NoisyTournament.P4.UB.checkR6_18
#print axioms NoisyTournament.P4.UB.hubR6_18
#print axioms NoisyTournament.P4.UB.valR6_18
#print axioms NoisyTournament.P4.UB.optR_6_18
#print axioms NoisyTournament.P4.UB.checkR7_12
#print axioms NoisyTournament.P4.UB.hubR7_12
#print axioms NoisyTournament.P4.UB.valR7_12
#print axioms NoisyTournament.P4.UB.optR_7_12
#print axioms NoisyTournament.P4.UB.checkR7_16
#print axioms NoisyTournament.P4.UB.hubR7_16
#print axioms NoisyTournament.P4.UB.valR7_16
#print axioms NoisyTournament.P4.UB.optR_7_16
#print axioms NoisyTournament.P4.UB.checkR7_17
#print axioms NoisyTournament.P4.UB.hubR7_17
#print axioms NoisyTournament.P4.UB.valR7_17
#print axioms NoisyTournament.P4.UB.optR_7_17
#print axioms NoisyTournament.P4.UB.checkR8_15
#print axioms NoisyTournament.P4.UB.hubR8_15
#print axioms NoisyTournament.P4.UB.valR8_15
#print axioms NoisyTournament.P4.UB.optR_8_15
#print axioms NoisyTournament.P4.UBD.checkR10_26
#print axioms NoisyTournament.P4.UBD.hubR10_26
#print axioms NoisyTournament.P4.UBD.vbR10_26
#print axioms NoisyTournament.P4.UBD.belowVB_R_10_26
#print axioms NoisyTournament.P4.UBD.checkR7_20
#print axioms NoisyTournament.P4.UBD.hubR7_20
#print axioms NoisyTournament.P4.UBD.vbR7_20
#print axioms NoisyTournament.P4.UBD.belowVB_R_7_20
#print axioms NoisyTournament.P4.UBD.checkR8_19
#print axioms NoisyTournament.P4.UBD.hubR8_19
#print axioms NoisyTournament.P4.UBD.vbR8_19
#print axioms NoisyTournament.P4.UBD.belowVB_R_8_19
#print axioms NoisyTournament.P4.UBD.checkR9_23
#print axioms NoisyTournament.P4.UBD.hubR9_23
#print axioms NoisyTournament.P4.UBD.vbR9_23
#print axioms NoisyTournament.P4.UBD.belowVB_R_9_23
#print axioms NoisyTournament.P4.UBD.checkR9_23h
#print axioms NoisyTournament.P4.UBD.hubR9_23h
#print axioms NoisyTournament.P4.UBD.vbR9_23h
#print axioms NoisyTournament.P4.UBD.belowVB_R_9_23h
