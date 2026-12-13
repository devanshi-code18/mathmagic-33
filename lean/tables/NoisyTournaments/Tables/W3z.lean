import NoisyTournaments.Fast

/-! Verified table: objective W, K = 3, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_0_0 : List (ℕ × ℕ) := [(0, 2)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_0_0 : ∀ nv ∈ valsW3_0_0,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 0) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (baseW0_spec 3)
    (T := buildTablesPar 3 0 (fun a => some (leafW 3 (rankTable 3) a)) [0]) (by native_decide)

/-- W(3,0) = 1/3 ≈ 0.333333. -/
theorem optW_3_0 : IsOptimalW (2 / 3 : ℚ) 3 0 (1 / 3 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 0
  rw [hDP_W3_0_0 (0, 2) (by simp [valsW3_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
