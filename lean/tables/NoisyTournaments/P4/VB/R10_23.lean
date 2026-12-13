import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 10, N = 23: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_10_23.dat`). -/
def dataR10_23 : String := include_str "../../../data/vb/R_10_23.dat"

/-- The explicit strategy: full depth-23 tree decoded from `dataR10_23`, leaf guesses by `guessR`. -/
def stratR10_23 : Strategy 10 (Equiv.Perm (Fin 10)) 23 :=
  decodeR 10 (by norm_num) dataR10_23.toUTF8 17 23 0 (zeroSt 10)

/-- Native evaluation of the strategy's exact integer value (units `1/(10! 3^23)`). -/
theorem valR10_23 : hStratValAPar (leafRgFast 10) 17 stratR10_23 (zeroSt 10) = 50404662444032 := by
  native_decide

/-- The volume bound `(1/10!) topSum(2/3, 10!, 23, 2^23)` equals `50404662444032/(10! 3^23)` (kernel). -/
theorem vbR10_23 : (((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 23 (2 ^ 23)
    = (196893212672 / 1334479559872725 : ℚ) := by
  rw [vbR_value (n := 50404662444032) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR10_23 : successR (2 / 3 : ℚ) stratR10_23 = (196893212672 / 1334479559872725 : ℚ) := by
  rw [stratR10_23, successR_decodeR _ _ _ _ _ valR10_23]
  norm_num [Nat.factorial]

/-- **R(10,23) = 196893212672/1334479559872725 ≈ 0.000147543**, the optimum over all adaptive horizon-23 strategies,
and it equals the volume bound. -/
theorem optR_10_23 : IsOptimalR (2 / 3 : ℚ) 10 23 (196893212672 / 1334479559872725 : ℚ) :=
  isOptimalR_of_vb stratR10_23 _ successR10_23 vbR10_23

/-- VB attained at R(10,23): the optimum equals the volume bound. -/
theorem vbAttainedR_10_23 : IsOptimalR (2 / 3 : ℚ) 10 23
    ((((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 23 (2 ^ 23)) := by
  rw [vbR10_23]; exact optR_10_23

end NoisyTournament.P4.VB
