import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective R, K = 5, N = 0..7: each strategy is read off
the tables by `extractR` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesR5 : Tables := buildTablesPar 5 0 (leafRFast (aboveTable 5)) [0, 1, 2, 3, 4, 5, 6, 7]

def svalsR5 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096), (7, 15872)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkR5 : checkStratsR 5 (by norm_num) tablesR5 svalsR5 = true := by native_decide

/-- Explicit strategy for R(5,0); success probability 1/120. -/
theorem stratR_5_0 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 0) = 1 / 120 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (0, 1) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,1); success probability 1/90. -/
theorem stratR_5_1 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 1) = 1 / 90 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (1, 4) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,2); success probability 2/135. -/
theorem stratR_5_2 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 2) = 2 / 135 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (2, 16) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,3); success probability 8/405. -/
theorem stratR_5_3 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 3) = 8 / 405 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (3, 64) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,4); success probability 32/1215. -/
theorem stratR_5_4 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 4) = 32 / 1215 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (4, 256) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,5); success probability 128/3645. -/
theorem stratR_5_5 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 5) = 128 / 3645 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (5, 1024) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,6); success probability 512/10935. -/
theorem stratR_5_6 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 6) = 512 / 10935 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (6, 4096) (by simp [svalsR5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(5,7); success probability 1984/32805. -/
theorem stratR_5_7 : successR (2 / 3 : ℚ) (extractR 5 (by norm_num) tablesR5 7) = 1984 / 32805 := by
  rw [successR_extract (by norm_num) tablesR5 svalsR5 checkR5 (7, 15872) (by simp [svalsR5])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
