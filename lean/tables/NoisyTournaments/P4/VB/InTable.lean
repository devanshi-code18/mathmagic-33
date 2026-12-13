import NoisyTournaments.P4.VBStrat
import NoisyTournaments.Tables.Ext.R6_8_12

/-! Ranking cells of LA's verified tables where the optimum equals the volume bound (kernel VB value). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- The volume bound at R(6,10) equals `892928/(6! 3^10)` (kernel). -/
theorem vbR6_10 : (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 10 (2 ^ 10)
    = (55808 / 2657205 : ℚ) := by
  rw [vbR_value (n := 892928) (by decide)]
  norm_num [Nat.factorial]

/-- VB attained at R(6,10) = 55808/2657205: the optimum (LA's table `Tables.Ext.optR_6_10`) equals the volume bound. -/
theorem vbAttainedR_6_10 : IsOptimalR (2 / 3 : ℚ) 6 10
    ((((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 10 (2 ^ 10)) := by
  rw [vbR6_10]; exact Tables.Ext.optR_6_10

/-- The volume bound at R(6,11) equals `2834432/(6! 3^11)` (kernel). -/
theorem vbR6_11 : (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 11 (2 ^ 11)
    = (177152 / 7971615 : ℚ) := by
  rw [vbR_value (n := 2834432) (by decide)]
  norm_num [Nat.factorial]

/-- VB attained at R(6,11) = 177152/7971615: the optimum (LA's table `Tables.Ext.optR_6_11`) equals the volume bound. -/
theorem vbAttainedR_6_11 : IsOptimalR (2 / 3 : ℚ) 6 11
    ((((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 11 (2 ^ 11)) := by
  rw [vbR6_11]; exact Tables.Ext.optR_6_11

/-- The volume bound at R(6,12) equals `9863168/(6! 3^12)` (kernel). -/
theorem vbR6_12 : (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 12 (2 ^ 12)
    = (616448 / 23914845 : ℚ) := by
  rw [vbR_value (n := 9863168) (by decide)]
  norm_num [Nat.factorial]

/-- VB attained at R(6,12) = 616448/23914845: the optimum (LA's table `Tables.Ext.optR_6_12`) equals the volume bound. -/
theorem vbAttainedR_6_12 : IsOptimalR (2 / 3 : ℚ) 6 12
    ((((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 12 (2 ^ 12)) := by
  rw [vbR6_12]; exact Tables.Ext.optR_6_12

end NoisyTournament.P4.VB
