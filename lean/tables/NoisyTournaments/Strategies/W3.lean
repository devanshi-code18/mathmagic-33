import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 3, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW3 : Tables := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW3 : List (ℕ × ℕ) := [(0, 2), (1, 8), (2, 28), (3, 88), (4, 280), (5, 888), (6, 2752), (7, 8608), (8, 26512), (9, 81984), (10, 251616), (11, 773088), (12, 2364224)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW3 : checkStratsW 3 (by norm_num) tablesW3 svalsW3 = true := by native_decide

/-- Explicit strategy for W(3,0); success probability 1/3. -/
theorem stratW_3_0 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 0) = 1 / 3 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (0, 2) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,1); success probability 4/9. -/
theorem stratW_3_1 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 1) = 4 / 9 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (1, 8) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,2); success probability 14/27. -/
theorem stratW_3_2 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 2) = 14 / 27 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (2, 28) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,3); success probability 44/81. -/
theorem stratW_3_3 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 3) = 44 / 81 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (3, 88) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,4); success probability 140/243. -/
theorem stratW_3_4 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 4) = 140 / 243 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (4, 280) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,5); success probability 148/243. -/
theorem stratW_3_5 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 5) = 148 / 243 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (5, 888) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,6); success probability 1376/2187. -/
theorem stratW_3_6 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 6) = 1376 / 2187 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (6, 2752) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,7); success probability 4304/6561. -/
theorem stratW_3_7 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 7) = 4304 / 6561 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (7, 8608) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,8); success probability 13256/19683. -/
theorem stratW_3_8 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 8) = 13256 / 19683 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (8, 26512) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,9); success probability 13664/19683. -/
theorem stratW_3_9 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 9) = 13664 / 19683 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (9, 81984) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,10); success probability 41936/59049. -/
theorem stratW_3_10 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 10) = 41936 / 59049 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (10, 251616) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,11); success probability 128848/177147. -/
theorem stratW_3_11 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 11) = 128848 / 177147 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (11, 773088) (by simp [svalsW3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(3,12); success probability 1182112/1594323. -/
theorem stratW_3_12 : successW (2 / 3 : ℚ) (extractW 3 (by norm_num) tablesW3 12) = 1182112 / 1594323 := by
  rw [successW_extract (by norm_num) tablesW3 svalsW3 checkW3 (12, 2364224) (by simp [svalsW3])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
