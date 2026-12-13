import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 3, N = 41..60 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR3_41_60 : List (ℕ × ℕ) := [(41, 192599845464526815232), (42, 581183496585924837376), (43, 1753338200986210009088), (44, 5287924141214973034496), (45, 15944542880942396538880), (46, 48063926970859311333376), (47, 144857954779884028952576), (48, 436474703993909509357568), (49, 1314916490936026465828864), (50, 3960439966756035232792576), (51, 11926592101115462892388352), (52, 35909285987935550902894592), (53, 108100975134419385969541120), (54, 325371731002970100320960512), (55, 979190088659670419646709760), (56, 2946388842793920414070341632), (57, 8864506321994000310992896000), (58, 26666261264501545362150916096), (59, 80207602440339859652300767232), (60, 241222680373642681763823091712)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R3_41_60 : ∀ nv ∈ valsR3_41_60,
    hDP (α := Equiv.Perm (Fin 3)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_R (phiRFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiRFast 3 (aboveTable 3)) [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60]) (by native_decide)

/-- R(3,41) = 96299922732263407616/109418989131512359209 ≈ 0.880102. -/
theorem optR_3_41 : IsOptimalR (2 / 3 : ℚ) 3 41 (96299922732263407616 / 109418989131512359209 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 41
  rw [hDP_R3_41_60 (41, 192599845464526815232) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,42) = 290591748292962418688/328256967394537077627 ≈ 0.885257. -/
theorem optR_3_42 : IsOptimalR (2 / 3 : ℚ) 3 42 (290591748292962418688 / 328256967394537077627 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 42
  rw [hDP_R3_41_60 (42, 581183496585924837376) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,43) = 876669100493105004544/984770902183611232881 ≈ 0.890226. -/
theorem optR_3_43 : IsOptimalR (2 / 3 : ℚ) 3 43 (876669100493105004544 / 984770902183611232881 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 43
  rw [hDP_R3_41_60 (43, 1753338200986210009088) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,44) = 2643962070607486517248/2954312706550833698643 ≈ 0.894950. -/
theorem optR_3_44 : IsOptimalR (2 / 3 : ℚ) 3 44 (2643962070607486517248 / 2954312706550833698643 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 44
  rw [hDP_R3_41_60 (44, 5287924141214973034496) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,45) = 7972271440471198269440/8862938119652501095929 ≈ 0.899507. -/
theorem optR_3_45 : IsOptimalR (2 / 3 : ℚ) 3 45 (7972271440471198269440 / 8862938119652501095929 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 45
  rw [hDP_R3_41_60 (45, 15944542880942396538880) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,46) = 24031963485429655666688/26588814358957503287787 ≈ 0.903837. -/
theorem optR_3_46 : IsOptimalR (2 / 3 : ℚ) 3 46 (24031963485429655666688 / 26588814358957503287787 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 46
  rw [hDP_R3_41_60 (46, 48063926970859311333376) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,47) = 72428977389942014476288/79766443076872509863361 ≈ 0.908013. -/
theorem optR_3_47 : IsOptimalR (2 / 3 : ℚ) 3 47 (72428977389942014476288 / 79766443076872509863361 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 47
  rw [hDP_R3_41_60 (47, 144857954779884028952576) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,48) = 218237351996954754678784/239299329230617529590083 ≈ 0.911985. -/
theorem optR_3_48 : IsOptimalR (2 / 3 : ℚ) 3 48 (218237351996954754678784 / 239299329230617529590083 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 48
  rw [hDP_R3_41_60 (48, 436474703993909509357568) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,49) = 657458245468013232914432/717897987691852588770249 ≈ 0.915810. -/
theorem optR_3_49 : IsOptimalR (2 / 3 : ℚ) 3 49 (657458245468013232914432 / 717897987691852588770249 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 49
  rw [hDP_R3_41_60 (49, 1314916490936026465828864) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,50) = 1980219983378017616396288/2153693963075557766310747 ≈ 0.919453. -/
theorem optR_3_50 : IsOptimalR (2 / 3 : ℚ) 3 50 (1980219983378017616396288 / 2153693963075557766310747 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 50
  rw [hDP_R3_41_60 (50, 3960439966756035232792576) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,51) = 5963296050557731446194176/6461081889226673298932241 ≈ 0.922956. -/
theorem optR_3_51 : IsOptimalR (2 / 3 : ℚ) 3 51 (5963296050557731446194176 / 6461081889226673298932241 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 51
  rw [hDP_R3_41_60 (51, 11926592101115462892388352) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,52) = 17954642993967775451447296/19383245667680019896796723 ≈ 0.926297. -/
theorem optR_3_52 : IsOptimalR (2 / 3 : ℚ) 3 52 (17954642993967775451447296 / 19383245667680019896796723 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 52
  rw [hDP_R3_41_60 (52, 35909285987935550902894592) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,53) = 54050487567209692984770560/58149737003040059690390169 ≈ 0.929505. -/
theorem optR_3_53 : IsOptimalR (2 / 3 : ℚ) 3 53 (54050487567209692984770560 / 58149737003040059690390169 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 53
  rw [hDP_R3_41_60 (53, 108100975134419385969541120) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,54) = 162685865501485050160480256/174449211009120179071170507 ≈ 0.932569. -/
theorem optR_3_54 : IsOptimalR (2 / 3 : ℚ) 3 54 (162685865501485050160480256 / 174449211009120179071170507 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 54
  rw [hDP_R3_41_60 (54, 325371731002970100320960512) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,55) = 489595044329835209823354880/523347633027360537213511521 ≈ 0.935506. -/
theorem optR_3_55 : IsOptimalR (2 / 3 : ℚ) 3 55 (489595044329835209823354880 / 523347633027360537213511521 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 55
  rw [hDP_R3_41_60 (55, 979190088659670419646709760) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,56) = 1473194421396960207035170816/1570042899082081611640534563 ≈ 0.938315. -/
theorem optR_3_56 : IsOptimalR (2 / 3 : ℚ) 3 56 (1473194421396960207035170816 / 1570042899082081611640534563 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 56
  rw [hDP_R3_41_60 (56, 2946388842793920414070341632) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,57) = 4432253160997000155496448000/4710128697246244834921603689 ≈ 0.941005. -/
theorem optR_3_57 : IsOptimalR (2 / 3 : ℚ) 3 57 (4432253160997000155496448000 / 4710128697246244834921603689 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 57
  rw [hDP_R3_41_60 (57, 8864506321994000310992896000) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,58) = 13333130632250772681075458048/14130386091738734504764811067 ≈ 0.943579. -/
theorem optR_3_58 : IsOptimalR (2 / 3 : ℚ) 3 58 (13333130632250772681075458048 / 14130386091738734504764811067 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 58
  rw [hDP_R3_41_60 (58, 26666261264501545362150916096) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,59) = 40103801220169929826150383616/42391158275216203514294433201 ≈ 0.946042. -/
theorem optR_3_59 : IsOptimalR (2 / 3 : ℚ) 3 59 (40103801220169929826150383616 / 42391158275216203514294433201 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 59
  rw [hDP_R3_41_60 (59, 80207602440339859652300767232) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(3,60) = 120611340186821340881911545856/127173474825648610542883299603 ≈ 0.948400. -/
theorem optR_3_60 : IsOptimalR (2 / 3 : ℚ) 3 60 (120611340186821340881911545856 / 127173474825648610542883299603 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 3)) RankCorrect (by norm_num) 60
  rw [hDP_R3_41_60 (60, 241222680373642681763823091712) (by simp [valsR3_41_60])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
