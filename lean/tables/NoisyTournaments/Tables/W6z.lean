import NoisyTournaments.Fast

/-! Verified table: objective W, K = 6, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW6_0_0 : List (ℕ × ℕ) := [(0, 120)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W6_0_0 : ∀ nv ∈ valsW6_0_0,
    hDP (α := Fin 6) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 0) _ (by norm_num) (canonFn_spec 6) hDP_relabel_W (baseW0_spec 6)
    (T := buildTablesPar 6 0 (fun a => some (leafW 6 (rankTable 6) a)) [0]) (by native_decide)

/-- W(6,0) = 1/6 ≈ 0.166667. -/
theorem optW_6_0 : IsOptimalW (2 / 3 : ℚ) 6 0 (1 / 6 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 0
  rw [hDP_W6_0_0 (0, 120) (by simp [valsW6_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
