import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective R, K = 2, N = 0..7: each strategy is read off
the tables by `extractR` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesR2 : Tables := buildTablesPar 2 0 (leafRFast (aboveTable 2)) [0, 1, 2, 3, 4, 5, 6, 7]

def svalsR2 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 12), (3, 40), (4, 120), (5, 384), (6, 1152), (7, 3616)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkR2 : checkStratsR 2 (by norm_num) tablesR2 svalsR2 = true := by native_decide

/-- Explicit strategy for R(2,0); success probability 1/2. -/
theorem stratR_2_0 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 0) = 1 / 2 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (0, 1) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,1); success probability 2/3. -/
theorem stratR_2_1 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 1) = 2 / 3 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (1, 4) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,2); success probability 2/3. -/
theorem stratR_2_2 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 2) = 2 / 3 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (2, 12) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,3); success probability 20/27. -/
theorem stratR_2_3 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 3) = 20 / 27 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (3, 40) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,4); success probability 20/27. -/
theorem stratR_2_4 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 4) = 20 / 27 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (4, 120) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,5); success probability 64/81. -/
theorem stratR_2_5 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 5) = 64 / 81 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (5, 384) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,6); success probability 64/81. -/
theorem stratR_2_6 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 6) = 64 / 81 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (6, 1152) (by simp [svalsR2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(2,7); success probability 1808/2187. -/
theorem stratR_2_7 : successR (2 / 3 : ℚ) (extractR 2 (by norm_num) tablesR2 7) = 1808 / 2187 := by
  rw [successR_extract (by norm_num) tablesR2 svalsR2 checkR2 (7, 3616) (by simp [svalsR2])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
