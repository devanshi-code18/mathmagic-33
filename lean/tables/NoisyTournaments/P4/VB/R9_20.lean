import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 9, N = 20: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_9_20.dat`). -/
def dataR9_20 : String := include_str "../../../data/vb/R_9_20.dat"

/-- The explicit strategy: full depth-20 tree decoded from `dataR9_20`, leaf guesses by `guessR`. -/
def stratR9_20 : Strategy 9 (Equiv.Perm (Fin 9)) 20 :=
  decodeR 9 (by norm_num) dataR9_20.toUTF8 14 20 0 (zeroSt 9)

/-- Native evaluation of the strategy's exact integer value (units `1/(9! 3^20)`). -/
theorem valR9_20 : hStratValAPar (leafRgFast 9) 14 stratR9_20 (zeroSt 9) = 740009443328 := by
  native_decide

/-- The volume bound `(1/9!) topSum(2/3, 9!, 20, 2^20)` equals `740009443328/(9! 3^20)` (kernel). -/
theorem vbR9_20 : (((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 20 (2 ^ 20)
    = (5781323776 / 9885033776835 : ℚ) := by
  rw [vbR_value (n := 740009443328) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR9_20 : successR (2 / 3 : ℚ) stratR9_20 = (5781323776 / 9885033776835 : ℚ) := by
  rw [stratR9_20, successR_decodeR _ _ _ _ _ valR9_20]
  norm_num [Nat.factorial]

/-- **R(9,20) = 5781323776/9885033776835 ≈ 0.000584856**, the optimum over all adaptive horizon-20 strategies,
and it equals the volume bound. -/
theorem optR_9_20 : IsOptimalR (2 / 3 : ℚ) 9 20 (5781323776 / 9885033776835 : ℚ) :=
  isOptimalR_of_vb stratR9_20 _ successR9_20 vbR9_20

/-- VB attained at R(9,20): the optimum equals the volume bound. -/
theorem vbAttainedR_9_20 : IsOptimalR (2 / 3 : ℚ) 9 20
    ((((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 20 (2 ^ 20)) := by
  rw [vbR9_20]; exact optR_9_20

end NoisyTournament.P4.VB
