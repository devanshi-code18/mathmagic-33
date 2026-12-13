import NoisyTournaments.Fast

/-! Verified table: objective W, K = 2, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW2_0_0 : List (ℕ × ℕ) := [(0, 1)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W2_0_0 : ∀ nv ∈ valsW2_0_0,
    hDP (α := Fin 2) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 0) _ (by norm_num) (canonFn_spec 2) hDP_relabel_W (baseW0_spec 2)
    (T := buildTablesPar 2 0 (fun a => some (leafW 2 (rankTable 2) a)) [0]) (by native_decide)

/-- W(2,0) = 1/2 ≈ 0.500000. -/
theorem optW_2_0 : IsOptimalW (2 / 3 : ℚ) 2 0 (1 / 2 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 2) WinnerCorrect (by norm_num) 0
  rw [hDP_W2_0_0 (0, 1) (by simp [valsW2_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
