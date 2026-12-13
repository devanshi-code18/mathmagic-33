import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective R, K = 6, N = 0..7: each strategy is read off
the tables by `extractR` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesR6 : Tables := buildTablesPar 6 0 (leafRFast (aboveTable 6)) [0, 1, 2, 3, 4, 5, 6, 7]

def svalsR6 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 64), (4, 256), (5, 1024), (6, 4096), (7, 16384)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkR6 : checkStratsR 6 (by norm_num) tablesR6 svalsR6 = true := by native_decide

/-- Explicit strategy for R(6,0); success probability 1/720. -/
theorem stratR_6_0 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 0) = 1 / 720 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (0, 1) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,1); success probability 1/540. -/
theorem stratR_6_1 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 1) = 1 / 540 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (1, 4) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,2); success probability 1/405. -/
theorem stratR_6_2 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 2) = 1 / 405 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (2, 16) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,3); success probability 4/1215. -/
theorem stratR_6_3 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 3) = 4 / 1215 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (3, 64) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,4); success probability 16/3645. -/
theorem stratR_6_4 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 4) = 16 / 3645 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (4, 256) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,5); success probability 64/10935. -/
theorem stratR_6_5 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 5) = 64 / 10935 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (5, 1024) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,6); success probability 256/32805. -/
theorem stratR_6_6 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 6) = 256 / 32805 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (6, 4096) (by simp [svalsR6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(6,7); success probability 1024/98415. -/
theorem stratR_6_7 : successR (2 / 3 : ℚ) (extractR 6 (by norm_num) tablesR6 7) = 1024 / 98415 := by
  rw [successR_extract (by norm_num) tablesR6 svalsR6 checkR6 (7, 16384) (by simp [svalsR6])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
