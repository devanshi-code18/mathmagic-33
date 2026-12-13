import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 7, N = 13..13 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR7_13_13 : List (ℕ × ℕ) := [(13, 54198272)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R7_13_13 : ∀ nv ∈ valsR7_13_13,
    hDP (α := Equiv.Perm (Fin 7)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 1) _ (by norm_num) (canonFn_spec 7) hDP_relabel_R (phiRFast_spec 7 (by norm_num))
    (T := buildTablesPar 7 1 (phiRFast 7 (aboveTable 7)) [13]) (by native_decide)

/-- R(7,13) = 3387392/502211745 ≈ 0.006745. -/
theorem optR_7_13 : IsOptimalR (2 / 3 : ℚ) 7 13 (3387392 / 502211745 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 13
  rw [hDP_R7_13_13 (13, 54198272) (by simp [valsR7_13_13])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
