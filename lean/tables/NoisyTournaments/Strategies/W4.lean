import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 4, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW4 : Tables := buildTablesPar 4 1 (phiFast 4 (groupsW 4)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW4 : List (ℕ × ℕ) := [(0, 6), (1, 24), (2, 84), (3, 288), (4, 912), (5, 2880), (6, 8992), (7, 28224), (8, 87488), (9, 271872), (10, 839872), (11, 2592000), (12, 7980672)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW4 : checkStratsW 4 (by norm_num) tablesW4 svalsW4 = true := by native_decide

/-- Explicit strategy for W(4,0); success probability 1/4. -/
theorem stratW_4_0 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 0) = 1 / 4 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (0, 6) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,1); success probability 1/3. -/
theorem stratW_4_1 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 1) = 1 / 3 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (1, 24) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,2); success probability 7/18. -/
theorem stratW_4_2 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 2) = 7 / 18 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (2, 84) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,3); success probability 4/9. -/
theorem stratW_4_3 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 3) = 4 / 9 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (3, 288) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,4); success probability 38/81. -/
theorem stratW_4_4 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 4) = 38 / 81 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (4, 912) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,5); success probability 40/81. -/
theorem stratW_4_5 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 5) = 40 / 81 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (5, 2880) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,6); success probability 1124/2187. -/
theorem stratW_4_6 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 6) = 1124 / 2187 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (6, 8992) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,7); success probability 392/729. -/
theorem stratW_4_7 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 7) = 392 / 729 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (7, 28224) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,8); success probability 10936/19683. -/
theorem stratW_4_8 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 8) = 10936 / 19683 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (8, 87488) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,9); success probability 3776/6561. -/
theorem stratW_4_9 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 9) = 3776 / 6561 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (9, 271872) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,10); success probability 104984/177147. -/
theorem stratW_4_10 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 10) = 104984 / 177147 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (10, 839872) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,11); success probability 4000/6561. -/
theorem stratW_4_11 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 11) = 4000 / 6561 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (11, 2592000) (by simp [svalsW4])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(4,12); success probability 332528/531441. -/
theorem stratW_4_12 : successW (2 / 3 : ℚ) (extractW 4 (by norm_num) tablesW4 12) = 332528 / 531441 := by
  rw [successW_extract (by norm_num) tablesW4 svalsW4 checkW4 (12, 7980672) (by simp [svalsW4])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
