import NoisyTournaments.Fast

/-! Verified table: objective W, K = 4, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_0_0 : List (ℕ × ℕ) := [(0, 6)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W4_0_0 : ∀ nv ∈ valsW4_0_0,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 0) _ (by norm_num) (canonFn_spec 4) hDP_relabel_W (baseW0_spec 4)
    (T := buildTablesPar 4 0 (fun a => some (leafW 4 (rankTable 4) a)) [0]) (by native_decide)

/-- W(4,0) = 1/4 ≈ 0.250000. -/
theorem optW_4_0 : IsOptimalW (2 / 3 : ℚ) 4 0 (1 / 4 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 0
  rw [hDP_W4_0_0 (0, 6) (by simp [valsW4_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
