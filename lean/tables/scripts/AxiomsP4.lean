import NoisyTournaments.P4.VBStrat
import NoisyTournaments.P4.CChecker
import NoisyTournaments.P4.BBChecker
import NoisyTournaments.Tables.Ext.R3_101_130
import NoisyTournaments.Tables.Ext.R3_131_160
import NoisyTournaments.P4.VB.InTable
import NoisyTournaments.P4.VB.R10_22
import NoisyTournaments.P4.VB.R10_23
import NoisyTournaments.P4.VB.R7_13
import NoisyTournaments.P4.VB.R7_14
import NoisyTournaments.P4.VB.R7_15
import NoisyTournaments.P4.VB.R8_16
import NoisyTournaments.P4.VB.R8_17
import NoisyTournaments.P4.VB.R8_18
import NoisyTournaments.P4.VB.R9_19
import NoisyTournaments.P4.VB.R9_20
import NoisyTournaments.P4.VB.R9_21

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
