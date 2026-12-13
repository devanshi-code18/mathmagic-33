import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 2, N = 61..79 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR2_61_79 : List (ℕ × ℕ) := [(61, 253442497624418069898336403456), (62, 760327492873254209695009210368), (63, 2281981978397693869841478320128), (64, 6845945935193081609524434960384), (65, 20545708866330453349530354057216), (66, 61637126598991360048591062171648), (67, 184973394215013904856343876993024), (68, 554920182645041714569031630979072), (69, 1665249367465556703190416806117376), (70, 4995748102396670109571250418352128), (71, 14991098998344270626353661198991360), (72, 44973296995032811879060983596974080), (73, 134950300215315377985231129237520384), (74, 404850900645946133955693387712561152), (75, 1214792688295226163100325247094620160), (76, 3644378064885678489300975741283860480), (77, 10935028823794307267112756834037923840), (78, 32805086471382921801338270502113771520), (79, 98430222126309783715723209453453967360)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R2_61_79 : ∀ nv ∈ valsR2_61_79,
    hDP (α := Equiv.Perm (Fin 2)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 2) (base := 1) _ (by norm_num) (canonFn_spec 2) hDP_relabel_R (phiRFast_spec 2 (by norm_num))
    (T := buildTablesPar 2 1 (phiRFast 2 (aboveTable 2)) [61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]) (by native_decide)

/-- R(2,61) = 126721248812209034949168201728/127173474825648610542883299603 ≈ 0.996444. -/
theorem optR_2_61 : IsOptimalR (2 / 3 : ℚ) 2 61 (126721248812209034949168201728 / 127173474825648610542883299603 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 61
  rw [hDP_R2_61_79 (61, 253442497624418069898336403456) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,62) = 126721248812209034949168201728/127173474825648610542883299603 ≈ 0.996444. -/
theorem optR_2_62 : IsOptimalR (2 / 3 : ℚ) 2 62 (126721248812209034949168201728 / 127173474825648610542883299603 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 62
  rw [hDP_R2_61_79 (62, 760327492873254209695009210368) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,63) = 1140990989198846934920739160064/1144561273430837494885949696427 ≈ 0.996881. -/
theorem optR_2_63 : IsOptimalR (2 / 3 : ℚ) 2 63 (1140990989198846934920739160064 / 1144561273430837494885949696427 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 63
  rw [hDP_R2_61_79 (63, 2281981978397693869841478320128) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,64) = 1140990989198846934920739160064/1144561273430837494885949696427 ≈ 0.996881. -/
theorem optR_2_64 : IsOptimalR (2 / 3 : ℚ) 2 64 (1140990989198846934920739160064 / 1144561273430837494885949696427 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 64
  rw [hDP_R2_61_79 (64, 6845945935193081609524434960384) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,65) = 380476090117230617583895445504/381520424476945831628649898809 ≈ 0.997263. -/
theorem optR_2_65 : IsOptimalR (2 / 3 : ℚ) 2 65 (380476090117230617583895445504 / 381520424476945831628649898809 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 65
  rw [hDP_R2_61_79 (65, 20545708866330453349530354057216) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,66) = 380476090117230617583895445504/381520424476945831628649898809 ≈ 0.997263. -/
theorem optR_2_66 : IsOptimalR (2 / 3 : ℚ) 2 66 (380476090117230617583895445504 / 381520424476945831628649898809 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 66
  rw [hDP_R2_61_79 (66, 61637126598991360048591062171648) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,67) = 30828899035835650809390646165504/30903154382632612361920641803529 ≈ 0.997597. -/
theorem optR_2_67 : IsOptimalR (2 / 3 : ℚ) 2 67 (30828899035835650809390646165504 / 30903154382632612361920641803529 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 67
  rw [hDP_R2_61_79 (67, 184973394215013904856343876993024) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,68) = 30828899035835650809390646165504/30903154382632612361920641803529 ≈ 0.997597. -/
theorem optR_2_68 : IsOptimalR (2 / 3 : ℚ) 2 68 (30828899035835650809390646165504 / 30903154382632612361920641803529 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 68
  rw [hDP_R2_61_79 (68, 554920182645041714569031630979072) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,69) = 277541561244259450531736134352896/278128389443693511257285776231761 ≈ 0.997890. -/
theorem optR_2_69 : IsOptimalR (2 / 3 : ℚ) 2 69 (277541561244259450531736134352896 / 278128389443693511257285776231761 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 69
  rw [hDP_R2_61_79 (69, 1665249367465556703190416806117376) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,70) = 277541561244259450531736134352896/278128389443693511257285776231761 ≈ 0.997890. -/
theorem optR_2_70 : IsOptimalR (2 / 3 : ℚ) 2 70 (277541561244259450531736134352896 / 278128389443693511257285776231761 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 70
  rw [hDP_R2_61_79 (70, 4995748102396670109571250418352128) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,71) = 832838833241348368130758955499520/834385168331080533771857328695283 ≈ 0.998147. -/
theorem optR_2_71 : IsOptimalR (2 / 3 : ℚ) 2 71 (832838833241348368130758955499520 / 834385168331080533771857328695283 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 71
  rw [hDP_R2_61_79 (71, 14991098998344270626353661198991360) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,72) = 832838833241348368130758955499520/834385168331080533771857328695283 ≈ 0.998147. -/
theorem optR_2_72 : IsOptimalR (2 / 3 : ℚ) 2 72 (832838833241348368130758955499520 / 834385168331080533771857328695283 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 72
  rw [hDP_R2_61_79 (72, 44973296995032811879060983596974080) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,73) = 67475150107657688992615564618760192/67585198634817523235520443624317923 ≈ 0.998372. -/
theorem optR_2_73 : IsOptimalR (2 / 3 : ℚ) 2 73 (67475150107657688992615564618760192 / 67585198634817523235520443624317923 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 73
  rw [hDP_R2_61_79 (73, 134950300215315377985231129237520384) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,74) = 67475150107657688992615564618760192/67585198634817523235520443624317923 ≈ 0.998372. -/
theorem optR_2_74 : IsOptimalR (2 / 3 : ℚ) 2 74 (67475150107657688992615564618760192 / 67585198634817523235520443624317923 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 74
  rw [hDP_R2_61_79 (74, 404850900645946133955693387712561152) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,75) = 607396344147613081550162623547310080/608266787713357709119683992618861307 ≈ 0.998569. -/
theorem optR_2_75 : IsOptimalR (2 / 3 : ℚ) 2 75 (607396344147613081550162623547310080 / 608266787713357709119683992618861307 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 75
  rw [hDP_R2_61_79 (75, 1214792688295226163100325247094620160) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,76) = 607396344147613081550162623547310080/608266787713357709119683992618861307 ≈ 0.998569. -/
theorem optR_2_76 : IsOptimalR (2 / 3 : ℚ) 2 76 (607396344147613081550162623547310080 / 608266787713357709119683992618861307 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 76
  rw [hDP_R2_61_79 (76, 3644378064885678489300975741283860480) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,77) = 1822504803965717877852126139006320640/1824800363140073127359051977856583921 ≈ 0.998742. -/
theorem optR_2_77 : IsOptimalR (2 / 3 : ℚ) 2 77 (1822504803965717877852126139006320640 / 1824800363140073127359051977856583921 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 77
  rw [hDP_R2_61_79 (77, 10935028823794307267112756834037923840) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,78) = 1822504803965717877852126139006320640/1824800363140073127359051977856583921 ≈ 0.998742. -/
theorem optR_2_78 : IsOptimalR (2 / 3 : ℚ) 2 78 (1822504803965717877852126139006320640 / 1824800363140073127359051977856583921 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 78
  rw [hDP_R2_61_79 (78, 32805086471382921801338270502113771520) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(2,79) = 49215111063154891857861604726726983680/49269609804781974438694403402127765867 ≈ 0.998894. -/
theorem optR_2_79 : IsOptimalR (2 / 3 : ℚ) 2 79 (49215111063154891857861604726726983680 / 49269609804781974438694403402127765867 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 2)) RankCorrect (by norm_num) 79
  rw [hDP_R2_61_79 (79, 98430222126309783715723209453453967360) (by simp [valsR2_61_79])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
