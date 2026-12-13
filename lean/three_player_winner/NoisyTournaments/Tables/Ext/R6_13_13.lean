import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 6, N = 13..13 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR6_13_13 : List (ℕ × ℕ) := [(13, 34504704)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R6_13_13 : ∀ nv ∈ valsR6_13_13,
    hDP (α := Equiv.Perm (Fin 6)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 1) _ (by norm_num) (canonFn_spec 6) hDP_relabel_R (phiRFast_spec 6 (by norm_num))
    (T := buildTablesPar 6 1 (phiRFast 6 (aboveTable 6)) [13]) (by native_decide)

/-- R(6,13) = 26624/885735 ≈ 0.030059. -/
theorem optR_6_13 : IsOptimalR (2 / 3 : ℚ) 6 13 (26624 / 885735 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 13
  rw [hDP_R6_13_13 (13, 34504704) (by simp [valsR6_13_13])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
