import NoisyTournaments.P4.CChecker

/-! Verified table (compact checker): objective W, K = 6, N ∈ [16] (p = 2/3, native evaluation). -/

namespace NoisyTournament.P4.CTab

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW6_16_16 : List (ℕ × ℕ) := [(16, 16186882944)]

/-- Key levels of the forward pass (untrusted), roots [16]. -/
def levelsW6_16_16 : List KeyLevel := buildKeyLevels 6 6 1 32 16384 (fun _ => 20) (canonKeySig 6 6 720) [16]

/-- Native evaluation of the compact checker. -/
theorem checkW6_16_16 :
    verifyRootsC 6 6 1 (phiFast 6 (groupsW 6)) (canonSig 6 6 720) 256 levelsW6_16_16 valsW6_16_16 = true := by
  native_decide

/-- Table check: every listed `hDP` value is exact. -/
theorem hDP_W6_16_16 : ∀ nv ∈ valsW6_16_16,
    hDP (α := Fin 6) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsC_sound (K := 6) WinnerCorrect (canonSig_spec 6 6 720) hDP_relabel_W (by norm_num) (by norm_num) (phiFast_spec 6 (by norm_num)) checkW6_16_16

/-- W(6,16) = 337226728/645700815 ≈ 0.522264678. -/
theorem optW_6_16 : IsOptimalW (2 / 3 : ℚ) 6 16 (337226728 / 645700815 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 16
  rw [hDP_W6_16_16 (16, 16186882944) (by simp [valsW6_16_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.CTab
