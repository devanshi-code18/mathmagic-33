import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 8, N = 17: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_8_17.dat`). -/
def dataR8_17 : String := include_str "../../../data/vb/R_8_17.dat"

/-- The explicit strategy: full depth-17 tree decoded from `dataR8_17`, leaf guesses by `guessR`. -/
def stratR8_17 : Strategy 8 (Equiv.Perm (Fin 8)) 17 :=
  decodeR 8 (by norm_num) dataR8_17.toUTF8 11 17 0 (zeroSt 8)

/-- Native evaluation of the strategy's exact integer value (units `1/(8! 3^17)`). -/
theorem valR8_17 : hStratValAPar (leafRgFast 8) 11 stratR8_17 (zeroSt 8) = 11232346112 := by
  native_decide

/-- The volume bound `(1/8!) topSum(2/3, 8!, 17, 2^17)` equals `11232346112/(8! 3^17)` (kernel). -/
theorem vbR8_17 : (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 17 (2 ^ 17)
    = (87752704 / 40679151345 : ℚ) := by
  rw [vbR_value (n := 11232346112) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR8_17 : successR (2 / 3 : ℚ) stratR8_17 = (87752704 / 40679151345 : ℚ) := by
  rw [stratR8_17, successR_decodeR _ _ _ _ _ valR8_17]
  norm_num [Nat.factorial]

/-- **R(8,17) = 87752704/40679151345 ≈ 0.002157191**, the optimum over all adaptive horizon-17 strategies,
and it equals the volume bound. -/
theorem optR_8_17 : IsOptimalR (2 / 3 : ℚ) 8 17 (87752704 / 40679151345 : ℚ) :=
  isOptimalR_of_vb stratR8_17 _ successR8_17 vbR8_17

/-- VB attained at R(8,17): the optimum equals the volume bound. -/
theorem vbAttainedR_8_17 : IsOptimalR (2 / 3 : ℚ) 8 17
    ((((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 17 (2 ^ 17)) := by
  rw [vbR8_17]; exact optR_8_17

end NoisyTournament.P4.VB
