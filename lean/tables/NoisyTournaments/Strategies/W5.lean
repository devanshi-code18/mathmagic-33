import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 5, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW5 : Tables := buildTablesPar 5 1 (phiFast 5 (groupsW 5)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW5 : List (ℕ × ℕ) := [(0, 24), (1, 96), (2, 336), (3, 1152), (4, 3744), (5, 11968), (6, 37760), (7, 118320), (8, 370200), (9, 1150528), (10, 3577888), (11, 11068480), (12, 34208336)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW5 : checkStratsW 5 (by norm_num) tablesW5 svalsW5 = true := by native_decide

/-- Explicit strategy for W(5,0); success probability 1/5. -/
theorem stratW_5_0 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 0) = 1 / 5 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (0, 24) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,1); success probability 4/15. -/
theorem stratW_5_1 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 1) = 4 / 15 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (1, 96) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,2); success probability 14/45. -/
theorem stratW_5_2 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 2) = 14 / 45 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (2, 336) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,3); success probability 16/45. -/
theorem stratW_5_3 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 3) = 16 / 45 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (3, 1152) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,4); success probability 52/135. -/
theorem stratW_5_4 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 4) = 52 / 135 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (4, 3744) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,5); success probability 1496/3645. -/
theorem stratW_5_5 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 5) = 1496 / 3645 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (5, 11968) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,6); success probability 944/2187. -/
theorem stratW_5_6 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 6) = 944 / 2187 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (6, 37760) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,7); success probability 986/2187. -/
theorem stratW_5_7 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 7) = 986 / 2187 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (7, 118320) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,8); success probability 3085/6561. -/
theorem stratW_5_8 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 8) = 3085 / 6561 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (8, 370200) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,9); success probability 143816/295245. -/
theorem stratW_5_9 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 9) = 143816 / 295245 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (9, 1150528) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,10); success probability 447236/885735. -/
theorem stratW_5_10 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 10) = 447236 / 885735 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (10, 3577888) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,11); success probability 276712/531441. -/
theorem stratW_5_11 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 11) = 276712 / 531441 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (11, 11068480) (by simp [svalsW5])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(5,12); success probability 4276042/7971615. -/
theorem stratW_5_12 : successW (2 / 3 : ℚ) (extractW 5 (by norm_num) tablesW5 12) = 4276042 / 7971615 := by
  rw [successW_extract (by norm_num) tablesW5 svalsW5 checkW5 (12, 34208336) (by simp [svalsW5])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
