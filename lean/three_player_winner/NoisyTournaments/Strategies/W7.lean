import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective W, K = 7, N = 0..12: each strategy is read off
the tables by `extractW` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesW7 : Tables := buildTablesPar 7 1 (phiFast 7 (groupsW 7)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def svalsW7 : List (ℕ × ℕ) := [(0, 720), (1, 2880), (2, 10080), (3, 34560), (4, 112320), (5, 362880), (6, 1166400), (7, 3706560), (8, 11703504), (9, 36806400), (10, 114887680), (11, 357631360), (12, 1109954480)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkW7 : checkStratsW 7 (by norm_num) tablesW7 svalsW7 = true := by native_decide

/-- Explicit strategy for W(7,0); success probability 1/7. -/
theorem stratW_7_0 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 0) = 1 / 7 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (0, 720) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,1); success probability 4/21. -/
theorem stratW_7_1 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 1) = 4 / 21 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (1, 2880) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,2); success probability 2/9. -/
theorem stratW_7_2 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 2) = 2 / 9 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (2, 10080) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,3); success probability 16/63. -/
theorem stratW_7_3 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 3) = 16 / 63 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (3, 34560) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,4); success probability 52/189. -/
theorem stratW_7_4 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 4) = 52 / 189 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (4, 112320) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,5); success probability 8/27. -/
theorem stratW_7_5 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 5) = 8 / 27 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (5, 362880) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,6); success probability 20/63. -/
theorem stratW_7_6 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 6) = 20 / 63 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (6, 1166400) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,7); success probability 572/1701. -/
theorem stratW_7_7 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 7) = 572 / 1701 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (7, 3706560) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,8); success probability 243823/688905. -/
theorem stratW_7_8 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 8) = 243823 / 688905 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (8, 11703504) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,9); success probability 5680/15309. -/
theorem stratW_7_9 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 9) = 5680 / 15309 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (9, 36806400) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,10); success probability 1436096/3720087. -/
theorem stratW_7_10 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 10) = 1436096 / 3720087 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (10, 114887680) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,11); success probability 4470392/11160261. -/
theorem stratW_7_11 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 11) = 4470392 / 11160261 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (11, 357631360) (by simp [svalsW7])]
  norm_num [Nat.factorial]

/-- Explicit strategy for W(7,12); success probability 13874431/33480783. -/
theorem stratW_7_12 : successW (2 / 3 : ℚ) (extractW 7 (by norm_num) tablesW7 12) = 13874431 / 33480783 := by
  rw [successW_extract (by norm_num) tablesW7 svalsW7 checkW7 (12, 1109954480) (by simp [svalsW7])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
