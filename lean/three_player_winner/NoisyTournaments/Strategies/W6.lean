import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 6, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW6 : Tables := buildTablesPar 6 1 (phiFast 6 (groupsW 6)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW6 : List (ℕ × ℕ) := [(0, 120), (1, 480), (2, 1680), (3, 5760), (4, 18720), (5, 60480), (6, 192960), (7, 609920), (8, 1918080), (9, 5987328), (10, 18632896), (11, 57862144), (12, 179115904)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW6 : checkStratsW 6 (by norm_num) tablesW6 svalsW6 = true := by native_decide

/-- Explicit strategy for W(6,0); success probability 1/6. -/
theorem stratW_6_0 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 0) = 1 / 6 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (0, 120) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,1); success probability 2/9. -/
theorem stratW_6_1 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 1) = 2 / 9 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (1, 480) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,2); success probability 7/27. -/
theorem stratW_6_2 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 2) = 7 / 27 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (2, 1680) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,3); success probability 8/27. -/
theorem stratW_6_3 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 3) = 8 / 27 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (3, 5760) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,4); success probability 26/81. -/
theorem stratW_6_4 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 4) = 26 / 81 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (4, 18720) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,5); success probability 28/81. -/
theorem stratW_6_5 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 5) = 28 / 81 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (5, 60480) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,6); success probability 268/729. -/
theorem stratW_6_6 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 6) = 268 / 729 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (6, 192960) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,7); success probability 7624/19683. -/
theorem stratW_6_7 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 7) = 7624 / 19683 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (7, 609920) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,8); success probability 296/729. -/
theorem stratW_6_8 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 8) = 296 / 729 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (8, 1918080) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,9); success probability 124736/295245. -/
theorem stratW_6_9 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 9) = 124736 / 295245 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (9, 5987328) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,10); success probability 1164556/2657205. -/
theorem stratW_6_10 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 10) = 1164556 / 2657205 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (10, 18632896) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,11); success probability 3616384/7971615. -/
theorem stratW_6_11 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 11) = 3616384 / 7971615 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (11, 57862144) (by simp [svalsW6])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(6,12); success probability 11194744/23914845. -/
theorem stratW_6_12 : successW (2 / 3 : ℚ) (extractW 6 (by norm_num) tablesW6 12) = 11194744 / 23914845 := by
  rw [successW_extract (by norm_num) tablesW6 svalsW6 checkW6 (12, 179115904) (by simp [svalsW6])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
