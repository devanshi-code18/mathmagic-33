import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective R, K = 4, N = 0..7: each strategy is read off
the tables by `extractR` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesR4 : Tables := buildTablesPar 4 0 (leafRFast (aboveTable 4)) [0, 1, 2, 3, 4, 5, 6, 7]

def svalsR4 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 896), (6, 2816), (7, 9728)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkR4 : checkStratsR 4 (by norm_num) tablesR4 svalsR4 = true := by native_decide

/-- Explicit strategy for R(4,0); success probability 1/24. -/
theorem stratR_4_0 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 0) = 1 / 24 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (0, 1) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,1); success probability 1/18. -/
theorem stratR_4_1 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 1) = 1 / 18 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (1, 4) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,2); success probability 2/27. -/
theorem stratR_4_2 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 2) = 2 / 27 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (2, 16) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,3); success probability 8/81. -/
theorem stratR_4_3 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 3) = 8 / 81 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (3, 64) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,4); success probability 32/243. -/
theorem stratR_4_4 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 4) = 32 / 243 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (4, 256) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,5); success probability 112/729. -/
theorem stratR_4_5 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 5) = 112 / 729 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (5, 896) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,6); success probability 352/2187. -/
theorem stratR_4_6 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 6) = 352 / 2187 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (6, 2816) (by simp [svalsR4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(4,7); success probability 1216/6561. -/
theorem stratR_4_7 : successR (2 / 3 : ℚ) (extractR 4 (by norm_num) tablesR4 7) = 1216 / 6561 := by
  rw [successR_extract (by norm_num) tablesR4 svalsR4 checkR4 (7, 9728) (by simp [svalsR4])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
