import NoisyTournaments.P1.Uniform

/-!
# P1(c): the min-margin rule is not always optimal (every `p ∈ (1/2, 1)`)

Players `A, B, C, D, E` = `0, 1, 2, 3, 4`.

* K = 5, N = 10: after `B>A, C>B, D>B, E>B, E>C` (5 games left) every optimal continuation, at
  every `p ∈ (1/2, 1)`, starts with the rematch `A-B`; the min-margin games there are exactly
  `C-D` and `D-E`, so no optimal continuation starts with a min-margin game. Full-horizon form:
  every horizon-10 strategy that is optimal at some `p ∈ (1/2, 1)` and opens with these games
  and results plays `A-B` next.
* K = 4, N = 12: after `B>A` three times and `C>B` (8 games left, `D` unplayed) every optimal
  continuation starts with `B-C`; the min-margin games are exactly `A-D, B-D, C-D`.

Native evaluation of the verified profile checker (`vforced_sound`) and of the margin
definition.
-/

namespace NoisyTournament.P1.Results

open Finset NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1V
  NoisyTournament.P1

/-! ## K = 5, N = 10 -/

/-- Net state after `B>A, C>B, D>B, E>B, E>C`. -/
def d5 : Net 5 := addNet (addNet (addNet (addNet (addNet (fun _ _ => 0) 1 0) 2 1) 3 1) 4 1) 4 2

/-- Implementation state of `d5`. -/
def s5 : St := addNetA 5 (addNetA 5 (addNetA 5 (addNetA 5 (addNetA 5 (zeroSt 5) 1 0) 2 1) 3 1) 4 1) 4 2

lemma toNet_s5 : toNet 5 s5 = d5 := by
  have h0 : (zeroSt 5).size = 5 * 5 := by simp [zeroSt]
  simp only [s5, d5]
  rw [toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA h0 (by decide), toNet_zeroSt]

lemma d5_antisymm : Antisymm d5 := by
  unfold d5
  refine antisymm_addNet (antisymm_addNet (antisymm_addNet (antisymm_addNet (antisymm_addNet
    (fun a b => by simp) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)

lemma d5_posPart : posPart d5 = 5 := by
  simp [posPart, Fin.sum_univ_five, d5, addNet]

/-- Children of `s5` for every game (roots of the profile tables, 4 games left). -/
def roots5 : List (ℕ × St) :=
  (pairsLTList 5).flatMap (fun x => [(4, addNetA 5 s5 x.1 x.2), (4, addNetA 5 s5 x.2 x.1)])

/-- Native check: at `s5` with 5 games left, every game other than `A-B` is strictly dominated
(upset profile) by `A-B`, whose children are simultaneously dominated. -/
theorem forced_K5 : vforced 10 5 (naTable 5) (canonFn 5) (vbuild 10 5 (naTable 5) roots5) s5 4 10
    [((0 : Fin 5), (1 : Fin 5))] = true := by native_decide

/-- **P1(c), K = 5, N = 10.** At the state after `B>A, C>B, D>B, E>B, E>C`, every continuation
(5 games) that is optimal at some `p ∈ (1/2, 1)` starts with the game `A-B`. -/
theorem K5_N10_forced_AB {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 5 (Equiv.Perm (Fin 5)) 5)
    (hopt : ContOptimal p d5 t) : sortPair (firstPair t) = (0, 1) := by
  have h := vforced_sound (F := ℝ) (by norm_num) forced_K5 (by rw [toNet_s5, d5_posPart])
    (by rw [toNet_s5]; exact d5_antisymm) hp hp1 t (by rw [toNet_s5]; exact hopt)
  simpa using h

/-- The min-margin games at `d5` are exactly `C-D` and `D-E` (margin 0); `A-B` is not one. -/
theorem K5_N10_minMargin : ∀ x ∈ pairs 5, IsMinMargin d5 x ↔ (sortPair x = (2, 3) ∨ sortPair x = (3, 4)) := by
  native_decide

/-- **P1(c), K = 5, N = 10, as requested.** Every optimal continuation (at any `p ∈ (1/2, 1)`)
starts with a game that is not of minimum margin (namely `A-B`). -/
theorem K5_N10_not_minMargin {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 5 (Equiv.Perm (Fin 5)) 5)
    (hopt : ContOptimal p d5 t) : ¬ IsMinMargin d5 (firstPair t) := by
  have hf := K5_N10_forced_AB hp hp1 t hopt
  rw [← isMinMargin_sortPair d5 _ (firstPair_ne t), hf]
  have h01 : ((0 : Fin 5), (1 : Fin 5)) ∈ pairs 5 := mem_pairs.2 (by decide)
  rw [K5_N10_minMargin _ h01]
  decide

/-- Horizon-10 strategies that open with `B-A`, then (after `B` won) `C-B`, then (after `C` won)
`D-B`, `E-B`, `E-C`, continuing with `t` after the results `B>A, C>B, D>B, E>B, E>C`. -/
def graft5 (t : Strategy 5 (Equiv.Perm (Fin 5)) 5) (X1 : Strategy 5 (Equiv.Perm (Fin 5)) 9)
    (X2 : Strategy 5 (Equiv.Perm (Fin 5)) 8) (X3 : Strategy 5 (Equiv.Perm (Fin 5)) 7)
    (X4 : Strategy 5 (Equiv.Perm (Fin 5)) 6) (X5 : Strategy 5 (Equiv.Perm (Fin 5)) 5) :
    Strategy 5 (Equiv.Perm (Fin 5)) 10 :=
  .game 1 0 (by decide) (.game 2 1 (by decide) (.game 3 1 (by decide) (.game 4 1 (by decide)
    (.game 4 2 (by decide) t X5) X4) X3) X2) X1

/-- Win counts after `B>A, C>B, D>B, E>B, E>C`. -/
def w5 : Wins 5 := addWin (addWin (addWin (addWin (addWin (fun _ _ => 0) 1 0) 2 1) 3 1) 4 1) 4 2

lemma graft5_success {F : Type*} [Field F] (p : F) (t t' : Strategy 5 (Equiv.Perm (Fin 5)) 5)
    X1 X2 X3 X4 X5 :
    successR p (graft5 t' X1 X2 X3 X4 X5) - successR p (graft5 t X1 X2 X3 X4 X5)
      = ((Nat.factorial 5 : ℕ) : F)⁻¹ * (netStratVal RankCorrect p t' d5 - netStratVal RankCorrect p t d5) := by
  unfold successR
  rw [success_eq_stratVal, success_eq_stratVal]
  simp only [graft5, stratVal]
  have hw : ∀ a, w5 a a = 0 := by intro a; simp [w5, addWin]; fin_cases a <;> simp
  have hnet : netOf w5 = d5 := by
    unfold w5 d5
    rw [netOf_addWin _ (by decide), netOf_addWin _ (by decide), netOf_addWin _ (by decide),
      netOf_addWin _ (by decide), netOf_addWin _ (by decide), netOf_zero]
  have hmin : minCount w5 = 0 := by simp [minCount, Fin.sum_univ_five, w5, addWin]
  have e1 := stratVal_eq_netStratVal RankCorrect p t w5 hw
  have e2 := stratVal_eq_netStratVal RankCorrect p t' w5 hw
  rw [hnet, hmin, pow_zero, one_mul] at e1 e2
  simp only [w5] at e1 e2
  rw [e1, e2]
  ring

/-- **P1(c), K = 5, full horizon N = 10.** Every horizon-10 strategy that is optimal at some
`p ∈ (1/2, 1)` and opens with `B-A, C-B, D-B, E-B, E-C` along the results `B>A, C>B, D>B, E>B, E>C`
plays `A-B` next (a game that is not of minimum margin there). -/
theorem K5_N10_global {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 5 (Equiv.Perm (Fin 5)) 5)
    X1 X2 X3 X4 X5 (hopt : OptimalAtR p (graft5 t X1 X2 X3 X4 X5)) :
    sortPair (firstPair t) = (0, 1) ∧ ¬ IsMinMargin d5 (firstPair t) := by
  have hc : ContOptimal p d5 t := by
    intro t'
    have h1 := hopt (graft5 t' X1 X2 X3 X4 X5)
    have h2 := graft5_success p t t' X1 X2 X3 X4 X5
    have hpos : (0 : ℝ) < ((Nat.factorial 5 : ℕ) : ℝ)⁻¹ := by positivity
    by_contra hlt
    rw [not_le] at hlt
    have : 0 < ((Nat.factorial 5 : ℕ) : ℝ)⁻¹ * (netStratVal RankCorrect p t' d5 - netStratVal RankCorrect p t d5) :=
      mul_pos hpos (by linarith)
    linarith
  exact ⟨K5_N10_forced_AB hp hp1 t hc, K5_N10_not_minMargin hp hp1 t hc⟩

/-! ## K = 4, N = 12 -/

/-- Net state after `B>A` three times and `C>B` (`D` unplayed). -/
def d4 : Net 4 := addNet (addNet (addNet (addNet (fun _ _ => 0) 1 0) 1 0) 1 0) 2 1

/-- Implementation state of `d4`. -/
def s4 : St := addNetA 4 (addNetA 4 (addNetA 4 (addNetA 4 (zeroSt 4) 1 0) 1 0) 1 0) 2 1

lemma toNet_s4 : toNet 4 s4 = d4 := by
  have h0 : (zeroSt 4).size = 4 * 4 := by simp [zeroSt]
  simp only [s4, d4]
  rw [toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA (by simp [size_addNetA, h0]) (by decide),
    toNet_addNetA h0 (by decide), toNet_zeroSt]

lemma d4_antisymm : Antisymm d4 := by
  unfold d4
  refine antisymm_addNet (antisymm_addNet (antisymm_addNet (antisymm_addNet
    (fun a b => by simp) (by decide)) (by decide)) (by decide)) (by decide)

lemma d4_posPart : posPart d4 = 4 := by
  simp [posPart, Fin.sum_univ_four, d4, addNet]

def roots4 : List (ℕ × St) :=
  (pairsLTList 4).flatMap (fun x => [(7, addNetA 4 s4 x.1 x.2), (7, addNetA 4 s4 x.2 x.1)])

/-- Native check: at `s4` with 8 games left, every game other than `B-C` is strictly dominated by
`B-C`, whose children are simultaneously dominated. -/
theorem forced_K4 : vforced 12 4 (naTable 4) (canonFn 4) (vbuild 12 4 (naTable 4) roots4) s4 7 12
    [((1 : Fin 4), (2 : Fin 4))] = true := by native_decide

/-- **P1(c), K = 4, N = 12.** At the state after `B>A` (three times) and `C>B`, every continuation
(8 games) that is optimal at some `p ∈ (1/2, 1)` starts with the game `B-C`. -/
theorem K4_N12_forced_BC {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 4 (Equiv.Perm (Fin 4)) 8)
    (hopt : ContOptimal p d4 t) : sortPair (firstPair t) = (1, 2) := by
  have h := vforced_sound (F := ℝ) (by norm_num) forced_K4 (by rw [toNet_s4, d4_posPart])
    (by rw [toNet_s4]; exact d4_antisymm) hp hp1 t (by rw [toNet_s4]; exact hopt)
  simpa using h

/-- The min-margin games at `d4` are exactly `A-D`, `B-D`, `C-D` (margin 0). -/
theorem K4_N12_minMargin : ∀ x ∈ pairs 4, IsMinMargin d4 x ↔
    (sortPair x = (0, 3) ∨ sortPair x = (1, 3) ∨ sortPair x = (2, 3)) := by
  native_decide

/-- **P1(c), K = 4, N = 12, as requested.** Every optimal continuation (at any `p ∈ (1/2, 1)`)
starts with a game that is not of minimum margin (namely `B-C`). -/
theorem K4_N12_not_minMargin {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 4 (Equiv.Perm (Fin 4)) 8)
    (hopt : ContOptimal p d4 t) : ¬ IsMinMargin d4 (firstPair t) := by
  have hf := K4_N12_forced_BC hp hp1 t hopt
  rw [← isMinMargin_sortPair d4 _ (firstPair_ne t), hf]
  have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈ pairs 4 := mem_pairs.2 (by decide)
  rw [K4_N12_minMargin _ h12]
  decide

/-- Horizon-12 strategies that open with `B-A` three times (after `B` won each) and then `C-B`,
continuing with `t` after the results `B>A, B>A, B>A, C>B`. -/
def graft4 (t : Strategy 4 (Equiv.Perm (Fin 4)) 8) (X1 : Strategy 4 (Equiv.Perm (Fin 4)) 11)
    (X2 : Strategy 4 (Equiv.Perm (Fin 4)) 10) (X3 : Strategy 4 (Equiv.Perm (Fin 4)) 9)
    (X4 : Strategy 4 (Equiv.Perm (Fin 4)) 8) : Strategy 4 (Equiv.Perm (Fin 4)) 12 :=
  .game 1 0 (by decide) (.game 1 0 (by decide) (.game 1 0 (by decide) (.game 2 1 (by decide) t X4) X3) X2) X1

def w4 : Wins 4 := addWin (addWin (addWin (addWin (fun _ _ => 0) 1 0) 1 0) 1 0) 2 1

lemma graft4_success {F : Type*} [Field F] (p : F) (t t' : Strategy 4 (Equiv.Perm (Fin 4)) 8) X1 X2 X3 X4 :
    successR p (graft4 t' X1 X2 X3 X4) - successR p (graft4 t X1 X2 X3 X4)
      = ((Nat.factorial 4 : ℕ) : F)⁻¹ * (netStratVal RankCorrect p t' d4 - netStratVal RankCorrect p t d4) := by
  unfold successR
  rw [success_eq_stratVal, success_eq_stratVal]
  simp only [graft4, stratVal]
  have hw : ∀ a, w4 a a = 0 := by intro a; simp [w4, addWin]; fin_cases a <;> simp
  have hnet : netOf w4 = d4 := by
    unfold w4 d4
    rw [netOf_addWin _ (by decide), netOf_addWin _ (by decide), netOf_addWin _ (by decide),
      netOf_addWin _ (by decide), netOf_zero]
  have hmin : minCount w4 = 0 := by simp [minCount, Fin.sum_univ_four, w4, addWin]
  have e1 := stratVal_eq_netStratVal RankCorrect p t w4 hw
  have e2 := stratVal_eq_netStratVal RankCorrect p t' w4 hw
  rw [hnet, hmin, pow_zero, one_mul] at e1 e2
  simp only [w4] at e1 e2
  rw [e1, e2]
  ring

/-- **P1(c), K = 4, full horizon N = 12.** Every horizon-12 strategy that is optimal at some
`p ∈ (1/2, 1)` and opens with `B-A, B-A, B-A, C-B` along the results `B>A, B>A, B>A, C>B` plays
`B-C` next, not a min-margin game. -/
theorem K4_N12_global {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy 4 (Equiv.Perm (Fin 4)) 8)
    X1 X2 X3 X4 (hopt : OptimalAtR p (graft4 t X1 X2 X3 X4)) :
    sortPair (firstPair t) = (1, 2) ∧ ¬ IsMinMargin d4 (firstPair t) := by
  have hc : ContOptimal p d4 t := by
    intro t'
    have h1 := hopt (graft4 t' X1 X2 X3 X4)
    have h2 := graft4_success p t t' X1 X2 X3 X4
    have hpos : (0 : ℝ) < ((Nat.factorial 4 : ℕ) : ℝ)⁻¹ := by positivity
    by_contra hlt
    rw [not_le] at hlt
    have : 0 < ((Nat.factorial 4 : ℕ) : ℝ)⁻¹ * (netStratVal RankCorrect p t' d4 - netStratVal RankCorrect p t d4) :=
      mul_pos hpos (by linarith)
    linarith
  exact ⟨K4_N12_forced_BC hp hp1 t hc, K4_N12_not_minMargin hp hp1 t hc⟩

end NoisyTournament.P1.Results
