import NoisyTournaments.Extract

/-! Explicit optimal strategies, objective R, K = 3, N = 0..7: each strategy is read off
the tables by `extractR` and its success probability is computed exactly (native evaluation). -/

namespace NoisyTournament.Strategies

open NoisyTournament NoisyTournament.Impl

/-- Tables used for extraction. -/
def tablesR3 : Tables := buildTablesPar 3 0 (leafRFast (aboveTable 3)) [0, 1, 2, 3, 4, 5, 6, 7]

def svalsR3 : List (ℕ × ℕ) := [(0, 1), (1, 4), (2, 16), (3, 56), (4, 176), (5, 592), (6, 1888), (7, 5984)]

/-- Exact values of the extracted strategies (native evaluation). -/
theorem checkR3 : checkStratsR 3 (by norm_num) tablesR3 svalsR3 = true := by native_decide

/-- Explicit strategy for R(3,0); success probability 1/6. -/
theorem stratR_3_0 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 0) = 1 / 6 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (0, 1) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,1); success probability 2/9. -/
theorem stratR_3_1 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 1) = 2 / 9 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (1, 4) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,2); success probability 8/27. -/
theorem stratR_3_2 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 2) = 8 / 27 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (2, 16) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,3); success probability 28/81. -/
theorem stratR_3_3 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 3) = 28 / 81 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (3, 56) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,4); success probability 88/243. -/
theorem stratR_3_4 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 4) = 88 / 243 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (4, 176) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,5); success probability 296/729. -/
theorem stratR_3_5 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 5) = 296 / 729 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (5, 592) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,6); success probability 944/2187. -/
theorem stratR_3_6 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 6) = 944 / 2187 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (6, 1888) (by simp [svalsR3])]
  norm_num [Nat.factorial]

/-- Explicit strategy for R(3,7); success probability 2992/6561. -/
theorem stratR_3_7 : successR (2 / 3 : ℚ) (extractR 3 (by norm_num) tablesR3 7) = 2992 / 6561 := by
  rw [successR_extract (by norm_num) tablesR3 svalsR3 checkR3 (7, 5984) (by simp [svalsR3])]
  norm_num [Nat.factorial]

end NoisyTournament.Strategies
