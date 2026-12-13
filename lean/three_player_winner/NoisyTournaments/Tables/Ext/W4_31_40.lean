import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 4, N = 31..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW4_31_40 : List (ℕ × ℕ) := [(31, 12230660379516928), (32, 36981216216989696), (33, 111829549580197888), (34, 337921601765523456), (35, 1021091061970731008), (36, 3083660273089134592), (37, 9311784083455148032), (38, 28105618126946467840), (39, 84822473686646341632), (40, 255886656095066980352)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W4_31_40 : ∀ nv ∈ valsW4_31_40,
    hDP (α := Fin 4) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_W (phiFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiFast 4 (groupsW 4)) [31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- W(4,31) = 1528832547439616/1853020188851841 ≈ 0.825049. -/
theorem optW_4_31 : IsOptimalW (2 / 3 : ℚ) 4 31 (1528832547439616 / 1853020188851841 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 31
  rw [hDP_W4_31_40 (31, 12230660379516928) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,32) = 4622652027123712/5559060566555523 ≈ 0.831553. -/
theorem optW_4_32 : IsOptimalW (2 / 3 : ℚ) 4 32 (4622652027123712 / 5559060566555523 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 32
  rw [hDP_W4_31_40 (32, 36981216216989696) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,33) = 13978693697524736/16677181699666569 ≈ 0.838193. -/
theorem optW_4_33 : IsOptimalW (2 / 3 : ℚ) 4 33 (13978693697524736 / 16677181699666569 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 33
  rw [hDP_W4_31_40 (33, 111829549580197888) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,34) = 14080066740230144/16677181699666569 ≈ 0.844271. -/
theorem optW_4_34 : IsOptimalW (2 / 3 : ℚ) 4 34 (14080066740230144 / 16677181699666569 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 34
  rw [hDP_W4_31_40 (34, 337921601765523456) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,35) = 127636382746341376/150094635296999121 ≈ 0.850373. -/
theorem optW_4_35 : IsOptimalW (2 / 3 : ℚ) 4 35 (127636382746341376 / 150094635296999121 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 35
  rw [hDP_W4_31_40 (35, 1021091061970731008) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,36) = 385457534136141824/450283905890997363 ≈ 0.856032. -/
theorem optW_4_36 : IsOptimalW (2 / 3 : ℚ) 4 36 (385457534136141824 / 450283905890997363 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 36
  rw [hDP_W4_31_40 (36, 3083660273089134592) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,37) = 1163973010431893504/1350851717672992089 ≈ 0.861659. -/
theorem optW_4_37 : IsOptimalW (2 / 3 : ℚ) 4 37 (1163973010431893504 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 37
  rw [hDP_W4_31_40 (37, 9311784083455148032) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,38) = 3513202265868308480/4052555153018976267 ≈ 0.866910. -/
theorem optW_4_38 : IsOptimalW (2 / 3 : ℚ) 4 38 (3513202265868308480 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 38
  rw [hDP_W4_31_40 (38, 28105618126946467840) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,39) = 3534269736943597568/4052555153018976267 ≈ 0.872109. -/
theorem optW_4_39 : IsOptimalW (2 / 3 : ℚ) 4 39 (3534269736943597568 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 39
  rw [hDP_W4_31_40 (39, 84822473686646341632) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(4,40) = 31985832011883372544/36472996377170786403 ≈ 0.876973. -/
theorem optW_4_40 : IsOptimalW (2 / 3 : ℚ) 4 40 (31985832011883372544 / 36472996377170786403 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 4) WinnerCorrect (by norm_num) 40
  rw [hDP_W4_31_40 (40, 255886656095066980352) (by simp [valsW4_31_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
