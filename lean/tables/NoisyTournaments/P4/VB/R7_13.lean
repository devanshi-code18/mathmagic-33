import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 7, N = 13: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_7_13.dat`). -/
def dataR7_13 : String := include_str "../../../data/vb/R_7_13.dat"

/-- The explicit strategy: full depth-13 tree decoded from `dataR7_13`, leaf guesses by `guessR`. -/
def stratR7_13 : Strategy 7 (Equiv.Perm (Fin 7)) 13 :=
  decodeR 7 (by norm_num) dataR7_13.toUTF8 7 13 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value (units `1/(7! 3^13)`). -/
theorem valR7_13 : hStratValAPar (leafRgFast 7) 7 stratR7_13 (zeroSt 7) = 54198272 := by
  native_decide

/-- The volume bound `(1/7!) topSum(2/3, 7!, 13, 2^13)` equals `54198272/(7! 3^13)` (kernel). -/
theorem vbR7_13 : (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 13 (2 ^ 13)
    = (3387392 / 502211745 : ℚ) := by
  rw [vbR_value (n := 54198272) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR7_13 : successR (2 / 3 : ℚ) stratR7_13 = (3387392 / 502211745 : ℚ) := by
  rw [stratR7_13, successR_decodeR _ _ _ _ _ valR7_13]
  norm_num [Nat.factorial]

/-- **R(7,13) = 3387392/502211745 ≈ 0.006744948**, the optimum over all adaptive horizon-13 strategies,
and it equals the volume bound. -/
theorem optR_7_13 : IsOptimalR (2 / 3 : ℚ) 7 13 (3387392 / 502211745 : ℚ) :=
  isOptimalR_of_vb stratR7_13 _ successR7_13 vbR7_13

/-- VB attained at R(7,13): the optimum equals the volume bound. -/
theorem vbAttainedR_7_13 : IsOptimalR (2 / 3 : ℚ) 7 13
    ((((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 13 (2 ^ 13)) := by
  rw [vbR7_13]; exact optR_7_13

end NoisyTournament.P4.VB
