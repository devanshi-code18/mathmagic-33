import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 2, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW2 : Tables := buildTablesPar 2 1 (phiFast 2 (groupsW 2)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW2 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 12), (3, 40), (4, 120), (5, 384), (6, 1152), (7, 3616), (8, 10848), (9, 33664), (10, 100992), (11, 311040), (12, 933120)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW2 : checkStratsW 2 (by norm_num) tablesW2 svalsW2 = true := by native_decide

/-- Explicit strategy for W(2,0); success probability 1/2. -/
theorem stratW_2_0 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 0) = 1 / 2 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (0, 1) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,1); success probability 2/3. -/
theorem stratW_2_1 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 1) = 2 / 3 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (1, 4) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,2); success probability 2/3. -/
theorem stratW_2_2 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 2) = 2 / 3 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (2, 12) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,3); success probability 20/27. -/
theorem stratW_2_3 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 3) = 20 / 27 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (3, 40) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,4); success probability 20/27. -/
theorem stratW_2_4 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 4) = 20 / 27 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (4, 120) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,5); success probability 64/81. -/
theorem stratW_2_5 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 5) = 64 / 81 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (5, 384) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,6); success probability 64/81. -/
theorem stratW_2_6 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 6) = 64 / 81 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (6, 1152) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,7); success probability 1808/2187. -/
theorem stratW_2_7 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 7) = 1808 / 2187 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (7, 3616) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,8); success probability 1808/2187. -/
theorem stratW_2_8 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 8) = 1808 / 2187 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (8, 10848) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,9); success probability 16832/19683. -/
theorem stratW_2_9 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 9) = 16832 / 19683 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (9, 33664) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,10); success probability 16832/19683. -/
theorem stratW_2_10 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 10) = 16832 / 19683 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (10, 100992) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,11); success probability 640/729. -/
theorem stratW_2_11 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 11) = 640 / 729 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (11, 311040) (by simp [svalsW2])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(2,12); success probability 640/729. -/
theorem stratW_2_12 : successW (2 / 3 : ℚ) (extractW 2 (by norm_num) tablesW2 12) = 640 / 729 := by
  rw [successW_extract (by norm_num) tablesW2 svalsW2 checkW2 (12, 933120) (by simp [svalsW2])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
