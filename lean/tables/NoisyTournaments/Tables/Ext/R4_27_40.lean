import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 4, N = 27..40 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR4_27_40 : List (ℕ × ℕ) := [(27, 89003444928512), (28, 274081665515520), (29, 842746497597440), (30, 2589591583326208), (31, 7946501726666752), (32, 24370115935993856), (33, 74650932721221632), (34, 228534212259479552), (35, 698941257891708928), (36, 2136355650383380480), (37, 6524353476636442624), (38, 19914156974308065280), (39, 60737069917220634624), (40, 185153223986203590656)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R4_27_40 : ∀ nv ∈ valsR4_27_40,
    hDP (α := Equiv.Perm (Fin 4)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 4) (base := 1) _ (by norm_num) (canonFn_spec 4) hDP_relabel_R (phiRFast_spec 4 (by norm_num))
    (T := buildTablesPar 4 1 (phiRFast 4 (aboveTable 4)) [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]) (by native_decide)

/-- R(4,27) = 11125430616064/22876792454961 ≈ 0.486320. -/
theorem optR_4_27 : IsOptimalR (2 / 3 : ℚ) 4 27 (11125430616064 / 22876792454961 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 27
  rw [hDP_R4_27_40 (27, 89003444928512) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,28) = 11420069396480/22876792454961 ≈ 0.499199. -/
theorem optR_4_28 : IsOptimalR (2 / 3 : ℚ) 4 28 (11420069396480 / 22876792454961 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 28
  rw [hDP_R4_27_40 (28, 274081665515520) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,29) = 105343312199680/205891132094649 ≈ 0.511646. -/
theorem optR_4_29 : IsOptimalR (2 / 3 : ℚ) 4 29 (105343312199680 / 205891132094649 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 29
  rw [hDP_R4_27_40 (29, 842746497597440) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,30) = 323698947915776/617673396283947 ≈ 0.524062. -/
theorem optR_4_30 : IsOptimalR (2 / 3 : ℚ) 4 30 (323698947915776 / 617673396283947 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 30
  rw [hDP_R4_27_40 (30, 2589591583326208) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,31) = 993312715833344/1853020188851841 ≈ 0.536051. -/
theorem optR_4_31 : IsOptimalR (2 / 3 : ℚ) 4 31 (993312715833344 / 1853020188851841 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 31
  rw [hDP_R4_27_40 (31, 7946501726666752) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,32) = 3046264491999232/5559060566555523 ≈ 0.547982. -/
theorem optR_4_32 : IsOptimalR (2 / 3 : ℚ) 4 32 (3046264491999232 / 5559060566555523 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 32
  rw [hDP_R4_27_40 (32, 24370115935993856) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,33) = 9331366590152704/16677181699666569 ≈ 0.559529. -/
theorem optR_4_33 : IsOptimalR (2 / 3 : ℚ) 4 33 (9331366590152704 / 16677181699666569 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 33
  rw [hDP_R4_27_40 (33, 74650932721221632) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,34) = 28566776532434944/50031545098999707 ≈ 0.570975. -/
theorem optR_4_34 : IsOptimalR (2 / 3 : ℚ) 4 34 (28566776532434944 / 50031545098999707 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 34
  rw [hDP_R4_27_40 (34, 228534212259479552) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,35) = 87367657236463616/150094635296999121 ≈ 0.582084. -/
theorem optR_4_35 : IsOptimalR (2 / 3 : ℚ) 4 35 (87367657236463616 / 150094635296999121 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 35
  rw [hDP_R4_27_40 (35, 698941257891708928) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,36) = 267044456297922560/450283905890997363 ≈ 0.593058. -/
theorem optR_4_36 : IsOptimalR (2 / 3 : ℚ) 4 36 (267044456297922560 / 450283905890997363 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 36
  rw [hDP_R4_27_40 (36, 2136355650383380480) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,37) = 815544184579555328/1350851717672992089 ≈ 0.603726. -/
theorem optR_4_37 : IsOptimalR (2 / 3 : ℚ) 4 37 (815544184579555328 / 1350851717672992089 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 37
  rw [hDP_R4_27_40 (37, 6524353476636442624) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,38) = 2489269621788508160/4052555153018976267 ≈ 0.614247. -/
theorem optR_4_38 : IsOptimalR (2 / 3 : ℚ) 4 38 (2489269621788508160 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 38
  rw [hDP_R4_27_40 (38, 19914156974308065280) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,39) = 2530711246550859776/4052555153018976267 ≈ 0.624473. -/
theorem optR_4_39 : IsOptimalR (2 / 3 : ℚ) 4 39 (2530711246550859776 / 4052555153018976267 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 39
  rw [hDP_R4_27_40 (39, 60737069917220634624) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(4,40) = 23144152998275448832/36472996377170786403 ≈ 0.634556. -/
theorem optR_4_40 : IsOptimalR (2 / 3 : ℚ) 4 40 (23144152998275448832 / 36472996377170786403 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 4)) RankCorrect (by norm_num) 40
  rw [hDP_R4_27_40 (40, 185153223986203590656) (by simp [valsR4_27_40])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
