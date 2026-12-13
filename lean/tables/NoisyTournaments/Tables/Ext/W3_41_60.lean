import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 3, N = 41..60 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_41_60 : List (ℕ × ℕ) := [(41, 206415139999166234624), (42, 621025030671131082752), (43, 1868488403501004750848), (44, 5619840864149252866048), (45, 16903664779816117207040), (46, 50827502081580802244608), (47, 152841658579657363947520), (48, 459471878949304736677888), (49, 1381332834132584698740736), (50, 4151711874645562021904384), (51, 12478801462511214620311552), (52, 37499343465930365401563136), (53, 112689884183876555986960384), (54, 338583761605926910061182976), (55, 1017306298169177536199655424), (56, 3056120266365108656367730688), (57, 9180966032261243250843582464), (58, 27577235761587514147224944640), (59, 82833916951564068291809902592), (60, 248782360395817041937087594496)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_41_60 : ∀ nv ∈ valsW3_41_60,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (phiFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]) (by native_decide)

/-- W(3,41) = 103207569999583117312/109418989131512359209 ≈ 0.943233. -/
theorem optW_3_41 : IsOptimalW (2 / 3 : ℚ) 3 41 (103207569999583117312 / 109418989131512359209 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 41
  rw [hDP_W3_41_60 (41, 206415139999166234624) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,42) = 310512515335565541376/328256967394537077627 ≈ 0.945943. -/
theorem optW_3_42 : IsOptimalW (2 / 3 : ℚ) 3 42 (310512515335565541376 / 328256967394537077627 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 42
  rw [hDP_W3_41_60 (42, 621025030671131082752) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,43) = 934244201750502375424/984770902183611232881 ≈ 0.948692. -/
theorem optW_3_43 : IsOptimalW (2 / 3 : ℚ) 3 43 (934244201750502375424 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 43
  rw [hDP_W3_41_60 (43, 1868488403501004750848) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,44) = 2809920432074626433024/2954312706550833698643 ≈ 0.951125. -/
theorem optW_3_44 : IsOptimalW (2 / 3 : ℚ) 3 44 (2809920432074626433024 / 2954312706550833698643 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 44
  rw [hDP_W3_41_60 (44, 5619840864149252866048) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,45) = 8451832389908058603520/8862938119652501095929 ≈ 0.953615. -/
theorem optW_3_45 : IsOptimalW (2 / 3 : ℚ) 3 45 (8451832389908058603520 / 8862938119652501095929 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 45
  rw [hDP_W3_41_60 (45, 16903664779816117207040) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,46) = 25413751040790401122304/26588814358957503287787 ≈ 0.955806. -/
theorem optW_3_46 : IsOptimalW (2 / 3 : ℚ) 3 46 (25413751040790401122304 / 26588814358957503287787 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 46
  rw [hDP_W3_41_60 (46, 50827502081580802244608) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,47) = 76420829289828681973760/79766443076872509863361 ≈ 0.958057. -/
theorem optW_3_47 : IsOptimalW (2 / 3 : ℚ) 3 47 (76420829289828681973760 / 79766443076872509863361 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 47
  rw [hDP_W3_41_60 (47, 152841658579657363947520) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,48) = 229735939474652368338944/239299329230617529590083 ≈ 0.960036. -/
theorem optW_3_48 : IsOptimalW (2 / 3 : ℚ) 3 48 (229735939474652368338944 / 239299329230617529590083 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 48
  rw [hDP_W3_41_60 (48, 459471878949304736677888) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,49) = 690666417066292349370368/717897987691852588770249 ≈ 0.962068. -/
theorem optW_3_49 : IsOptimalW (2 / 3 : ℚ) 3 49 (690666417066292349370368 / 717897987691852588770249 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 49
  rw [hDP_W3_41_60 (49, 1381332834132584698740736) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,50) = 2075855937322781010952192/2153693963075557766310747 ≈ 0.963858. -/
theorem optW_3_50 : IsOptimalW (2 / 3 : ℚ) 3 50 (2075855937322781010952192 / 2153693963075557766310747 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 50
  rw [hDP_W3_41_60 (50, 4151711874645562021904384) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,51) = 6239400731255607310155776/6461081889226673298932241 ≈ 0.965690. -/
theorem optW_3_51 : IsOptimalW (2 / 3 : ℚ) 3 51 (6239400731255607310155776 / 6461081889226673298932241 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 51
  rw [hDP_W3_41_60 (51, 12478801462511214620311552) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,52) = 18749671732965182700781568/19383245667680019896796723 ≈ 0.967313. -/
theorem optW_3_52 : IsOptimalW (2 / 3 : ℚ) 3 52 (18749671732965182700781568 / 19383245667680019896796723 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 52
  rw [hDP_W3_41_60 (52, 37499343465930365401563136) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,53) = 56344942091938277993480192/58149737003040059690390169 ≈ 0.968963. -/
theorem optW_3_53 : IsOptimalW (2 / 3 : ℚ) 3 53 (56344942091938277993480192 / 58149737003040059690390169 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 53
  rw [hDP_W3_41_60 (53, 112689884183876555986960384) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,54) = 169291880802963455030591488/174449211009120179071170507 ≈ 0.970436. -/
theorem optW_3_54 : IsOptimalW (2 / 3 : ℚ) 3 54 (169291880802963455030591488 / 174449211009120179071170507 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 54
  rw [hDP_W3_41_60 (54, 338583761605926910061182976) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,55) = 508653149084588768099827712/523347633027360537213511521 ≈ 0.971922. -/
theorem optW_3_55 : IsOptimalW (2 / 3 : ℚ) 3 55 (508653149084588768099827712 / 523347633027360537213511521 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 55
  rw [hDP_W3_41_60 (55, 1017306298169177536199655424) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,56) = 1528060133182554328183865344/1570042899082081611640534563 ≈ 0.973260. -/
theorem optW_3_56 : IsOptimalW (2 / 3 : ℚ) 3 56 (1528060133182554328183865344 / 1570042899082081611640534563 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 56
  rw [hDP_W3_41_60 (56, 3056120266365108656367730688) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,57) = 4590483016130621625421791232/4710128697246244834921603689 ≈ 0.974598. -/
theorem optW_3_57 : IsOptimalW (2 / 3 : ℚ) 3 57 (4590483016130621625421791232 / 4710128697246244834921603689 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 57
  rw [hDP_W3_41_60 (57, 9180966032261243250843582464) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,58) = 4596205960264585691204157440/4710128697246244834921603689 ≈ 0.975813. -/
theorem optW_3_58 : IsOptimalW (2 / 3 : ℚ) 3 58 (4596205960264585691204157440 / 4710128697246244834921603689 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 58
  rw [hDP_W3_41_60 (58, 27577235761587514147224944640) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,59) = 41416958475782034145904951296/42391158275216203514294433201 ≈ 0.977019. -/
theorem optW_3_59 : IsOptimalW (2 / 3 : ℚ) 3 59 (41416958475782034145904951296 / 42391158275216203514294433201 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 59
  rw [hDP_W3_41_60 (59, 82833916951564068291809902592) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,60) = 124391180197908520968543797248/127173474825648610542883299603 ≈ 0.978122. -/
theorem optW_3_60 : IsOptimalW (2 / 3 : ℚ) 3 60 (124391180197908520968543797248 / 127173474825648610542883299603 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 60
  rw [hDP_W3_41_60 (60, 248782360395817041937087594496) (by simp [valsW3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
