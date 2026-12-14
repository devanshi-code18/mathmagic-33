import NoisyTournaments.P4.CChecker

/-! Verified table (compact checker): objective W, K = 4, N ∈ [41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] (p = 2/3, native evaluation). -/

namespace NoisyTournament.P4.CTab

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_41_61p1 : List (ℕ × ℕ) := [(41, 771867141201389486080), (43, 7017268865063875575808), (45, 63741853041909712158720), (47, 578556863773076362952704), (49, 5247625320959627344609280), (51, 47566661268348549928452096), (53, 430918298118819904887717888), (55, 3901751778117285419997200384), (57, 35311425502221196595460833280), (59, 319432225944365369623459135488), (61, 2888456356780993959344432218112)]

/-- Key levels of the forward pass (untrusted), roots [61]. -/
def levelsW4_41_61p1 : List KeyLevel := buildKeyLevels 4 8 1 32 65536 (fun _ => 20) (canonKeySig 4 8 720) [61]

/-- Native evaluation of the compact checker. -/
theorem checkW4_41_61p1 :
    verifyRootsC 4 8 1 (phiFast 4 (groupsW 4)) (canonSig 4 8 720) 1024 levelsW4_41_61p1 valsW4_41_61p1 = true := by
  native_decide

/-- Table check: every listed `hDP` value is exact. -/
theorem hDP_W4_41_61p1 : ∀ nv ∈ valsW4_41_61p1,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsC_sound (K := 4) WinnerCorrect (canonSig_spec 4 8 720) hDP_relabel_W (by norm_num) (by norm_num) (phiFast_spec 4 (by norm_num)) checkW4_41_61p1

/-- W(4,41) = 96483392650173685760/109418989131512359209 ≈ 0.881779236. -/
theorem optW_4_41 : IsOptimalW (2 / 3 : ℚ) 4 41 (96483392650173685760 / 109418989131512359209 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 41
  rw [hDP_W4_41_61p1 (41, 771867141201389486080) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,43) = 877158608132984446976/984770902183611232881 ≈ 0.890723524. -/
theorem optW_4_43 : IsOptimalW (2 / 3 : ℚ) 4 43 (877158608132984446976 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 43
  rw [hDP_W4_41_61p1 (43, 7017268865063875575808) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,45) = 2655910543412904673280/2954312706550833698643 ≈ 0.898994388. -/
theorem optW_4_45 : IsOptimalW (2 / 3 : ℚ) 4 45 (2655910543412904673280 / 2954312706550833698643 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 45
  rw [hDP_W4_41_61p1 (45, 63741853041909712158720) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,47) = 72319607971634545369088/79766443076872509863361 ≈ 0.906642006. -/
theorem optW_4_47 : IsOptimalW (2 / 3 : ℚ) 4 47 (72319607971634545369088 / 79766443076872509863361 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 47
  rw [hDP_W4_41_61p1 (47, 578556863773076362952704) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,49) = 655953165119953418076160/717897987691852588770249 ≈ 0.913713614. -/
theorem optW_4_49 : IsOptimalW (2 / 3 : ℚ) 4 49 (655953165119953418076160 / 717897987691852588770249 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 49
  rw [hDP_W4_41_61p1 (49, 5247625320959627344609280) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,51) = 220216024390502545965056/239299329230617529590083 ≈ 0.920253413. -/
theorem optW_4_51 : IsOptimalW (2 / 3 : ℚ) 4 51 (220216024390502545965056 / 239299329230617529590083 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 51
  rw [hDP_W4_41_61p1 (51, 47566661268348549928452096) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,53) = 17954929088284162703654912/19383245667680019896796723 ≈ 0.926311795. -/
theorem optW_4_53 : IsOptimalW (2 / 3 : ℚ) 4 53 (17954929088284162703654912 / 19383245667680019896796723 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 53
  rw [hDP_W4_41_61p1 (53, 430918298118819904887717888) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,55) = 487718972264660677499650048/523347633027360537213511521 ≈ 0.931921617. -/
theorem optW_4_55 : IsOptimalW (2 / 3 : ℚ) 4 55 (487718972264660677499650048 / 523347633027360537213511521 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 55
  rw [hDP_W4_41_61p1 (55, 3901751778117285419997200384) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,57) = 1471309395925883191477534720/1570042899082081611640534563 ≈ 0.937114137. -/
theorem optW_4_57 : IsOptimalW (2 / 3 : ℚ) 4 57 (1471309395925883191477534720 / 1570042899082081611640534563 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 57
  rw [hDP_W4_41_61p1 (57, 35311425502221196595460833280) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,59) = 13309676081015223734310797312/14130386091738734504764811067 ≈ 0.941918784. -/
theorem optW_4_59 : IsOptimalW (2 / 3 : ℚ) 4 59 (13309676081015223734310797312 / 14130386091738734504764811067 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 59
  rw [hDP_W4_41_61p1 (59, 319432225944365369623459135488) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,61) = 361057044597624244918054027264/381520424476945831628649898809 ≈ 0.946363606. -/
theorem optW_4_61 : IsOptimalW (2 / 3 : ℚ) 4 61 (361057044597624244918054027264 / 381520424476945831628649898809 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 61
  rw [hDP_W4_41_61p1 (61, 2888456356780993959344432218112) (by simp [valsW4_41_61p1])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.P4.CTab
