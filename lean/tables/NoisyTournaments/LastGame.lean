import NoisyTournaments.Compute

/-!
# Last-game lemma for the winner objective, in integer DP form

For an antisymmetric net state `d` with one game left,
`hDP W 1 d = max_{y ≠ y'} (2 Z_y + max(Z_y, 2 Z_y'))`, `Z_y = Σ_{σ : y on top} 2^{agree σ d}`.
(The optimal last game is leader vs runner-up.) Used as the base level `r = 1` of the
winner tables.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ}

/-- Winner mass `Z_y(d)`. -/
def zW (d : Net K) (y : Fin K) : ℕ :=
  ∑ σ : Equiv.Perm (Fin K), if WinnerCorrect y σ then 2 ^ agree σ d else 0

/-- `Φ(Z) = max_{y ≠ y'} (2 Z_y + max(Z_y, 2 Z_y'))` (0 if `K < 2`). -/
def phiW (Z : Fin K → ℕ) : ℕ := (pairs K).sup (fun x => 2 * Z x.1 + max (Z x.1) (2 * Z x.2))

lemma better_swap {σ : Equiv.Perm (Fin K)} {i j : Fin K} (hij : i ≠ j) :
    Better σ j i ↔ ¬ Better σ i j := by
  have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
  simp only [Better]
  constructor
  · intro h h'; exact absurd (lt_trans h h') (lt_irrefl _)
  · intro h; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hσ)

lemma sum_two_changes {i j : Fin K} (hij : i ≠ j) (f f' : Fin K → Fin K → ℕ)
    (h : ∀ a b, ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → f' a b = f a b) :
    (∑ a, ∑ b, f' a b) + f i j + f j i = (∑ a, ∑ b, f a b) + f' i j + f' j i := by
  rw [← Fintype.sum_prod_type' f', ← Fintype.sum_prod_type' f]
  have hm1 : (i, j) ∈ (univ : Finset (Fin K × Fin K)) := mem_univ _
  have hm2 : (j, i) ∈ (univ : Finset (Fin K × Fin K)).erase (i, j) := by
    simp [Prod.ext_iff, hij, Ne.symm hij]
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
    ← Finset.add_sum_erase _ (fun x : Fin K × Fin K => f x.1 x.2) hm1,
    ← Finset.add_sum_erase _ (fun x : Fin K × Fin K => f x.1 x.2) hm2]
  have hrest : ∑ x ∈ ((univ : Finset (Fin K × Fin K)).erase (i, j)).erase (j, i), f' x.1 x.2
      = ∑ x ∈ ((univ : Finset (Fin K × Fin K)).erase (i, j)).erase (j, i), f x.1 x.2 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [mem_erase, mem_univ, and_true, ne_eq, Prod.ext_iff] at hx
    exact h x.1 x.2 hx.2 hx.1
  rw [hrest]
  simp only
  ring

/-- Per-order effect of one game on the leaf weight. -/
lemma hGain_mul_pow_agree {d : Net K} (hd : Antisymm d) {i j : Fin K} (hij : i ≠ j)
    (σ : Equiv.Perm (Fin K)) :
    hGain d i j * 2 ^ agree σ (addNet d i j) = 2 ^ agree σ d * (if Better σ i j then 2 else 1) := by
  let f : Fin K → Fin K → ℕ := fun a b => if Better σ a b then (d a b).toNat else 0
  let f' : Fin K → Fin K → ℕ := fun a b => if Better σ a b then (addNet d i j a b).toNat else 0
  have hfe : ∀ a b, ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → f' a b = f a b := by
    intro a b h1 h2
    simp only [f', f, addNet, h1, h2, if_false]
  have hsum := sum_two_changes hij f f' hfe
  have hA : agree σ d = ∑ a, ∑ b, f a b := rfl
  have hA' : agree σ (addNet d i j) = ∑ a, ∑ b, f' a b := rfl
  rw [← hA, ← hA'] at hsum
  have e1 : f' i j = if Better σ i j then (d i j + 1).toNat else 0 := by
    simp [f', addNet]
  have e2 : f' j i = if Better σ j i then (d j i - 1).toNat else 0 := by
    simp [f', addNet, hij, Ne.symm hij]
  rw [e1, e2] at hsum
  simp only [f] at hsum
  have h1 : d j i = - d i j := hd i j
  rw [h1] at hsum
  have hsw := better_swap (σ := σ) hij
  simp only [hGain]
  by_cases hb : Better σ i j
  · have hb' : ¬ Better σ j i := fun h => (hsw.1 h) hb
    simp only [hb, hb', if_true, if_false] at hsum ⊢
    by_cases hn : d i j < 0
    · simp only [hn, if_true]
      rw [show agree σ (addNet d i j) = agree σ d by omega]; ring
    · simp only [hn, if_false]
      rw [show agree σ (addNet d i j) = agree σ d + 1 by omega]; ring
  · have hb' : Better σ j i := hsw.2 hb
    simp only [hb, hb', if_true, if_false] at hsum ⊢
    by_cases hn : d i j < 0
    · simp only [hn, if_true]
      rw [show agree σ d = agree σ (addNet d i j) + 1 by omega]; ring
    · simp only [hn, if_false]
      rw [show agree σ (addNet d i j) = agree σ d by omega]; ring

/-- `P^{ij}_y = Σ_{σ : y top} 2^{agree σ d} · (2 if i above j else 1)`. -/
def pW (d : Net K) (i j : Fin K) (y : Fin K) : ℕ :=
  ∑ σ : Equiv.Perm (Fin K),
    if WinnerCorrect y σ then 2 ^ agree σ d * (if Better σ i j then 2 else 1) else 0

lemma hGain_mul_zW {d : Net K} (hd : Antisymm d) {i j : Fin K} (hij : i ≠ j) (y : Fin K) :
    hGain d i j * zW (addNet d i j) y = pW d i j y := by
  simp only [zW, pW, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hc : WinnerCorrect y σ
  · simp only [hc, if_true]; exact hGain_mul_pow_agree hd hij σ
  · simp [hc]

lemma pW_add (d : Net K) {i j : Fin K} (hij : i ≠ j) (y : Fin K) :
    pW d i j y + pW d j i y = 3 * zW d y := by
  simp only [pW, zW, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hsw := better_swap (σ := σ) hij
  split_ifs <;> first | omega | (simp_all; done) | ring_nf | skip
  all_goals (try (exfalso; tauto))

lemma pW_le (d : Net K) (i j y : Fin K) : pW d i j y ≤ 2 * zW d y := by
  simp only [pW, zW, Finset.mul_sum]
  refine Finset.sum_le_sum (fun σ _ => ?_)
  split_ifs <;> omega

lemma pW_top (d : Net K) {i j : Fin K} (hij : i ≠ j) : pW d i j i = 2 * zW d i := by
  simp only [pW, zW, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hc : WinnerCorrect i σ
  · have hb : Better σ i j := by
      simp only [WinnerCorrect] at hc
      simp only [Better, Fin.lt_def, hc]
      have : σ j ≠ σ i := fun h => hij (σ.injective h).symm
      rw [Fin.ne_iff_vne] at this
      omega
    simp [hc, hb, mul_comm]
  · simp [hc]

lemma pW_bot (d : Net K) {i j : Fin K} (hij : i ≠ j) : pW d j i i = zW d i := by
  simp only [pW, zW]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hc : WinnerCorrect i σ
  · have hb : ¬ Better σ j i := by
      simp only [WinnerCorrect] at hc
      simp only [Better, Fin.lt_def, hc]
      omega
    simp [hc, hb]
  · simp [hc]

section Ineq

lemma sum_sup'_le_phi [Nonempty (Fin K)] (hK : 2 ≤ K) (Z P Q : Fin K → ℕ) (hPQ : ∀ y, P y + Q y = 3 * Z y)
    (hP : ∀ y, P y ≤ 2 * Z y) (hQ : ∀ y, Q y ≤ 2 * Z y) :
    univ.sup' univ_nonempty P + univ.sup' univ_nonempty Q ≤ phiW Z := by
  obtain ⟨y1, -, h1⟩ := Finset.exists_mem_eq_sup' univ_nonempty P
  obtain ⟨y2, -, h2⟩ := Finset.exists_mem_eq_sup' univ_nonempty Q
  rw [h1, h2]
  by_cases hy : y1 = y2
  · subst hy
    obtain ⟨y', hy'⟩ : ∃ y', y' ≠ y1 := by
      by_cases h0 : y1 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    have hmem : (y1, y') ∈ pairs K := mem_pairs.2 (Ne.symm hy')
    have := Finset.le_sup (f := fun x : Fin K × Fin K => 2 * Z x.1 + max (Z x.1) (2 * Z x.2)) hmem
    simp only at this
    have := hPQ y1
    have := le_max_left (Z y1) (2 * Z y')
    unfold phiW; omega
  · have hmem : (y1, y2) ∈ pairs K := mem_pairs.2 hy
    have := Finset.le_sup (f := fun x : Fin K × Fin K => 2 * Z x.1 + max (Z x.1) (2 * Z x.2)) hmem
    simp only at this
    have := hP y1
    have := hQ y2
    have := le_max_right (Z y1) (2 * Z y2)
    unfold phiW; omega

end Ineq

/-- **Last-game lemma** (integer form, `p = 2/3`): for an antisymmetric net state with one
game left, `hDP W 1 d = Φ(Z(d))`. -/
theorem hDP_W_one (hK : 2 ≤ K) (d : Net K) (hd : Antisymm d) :
    haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    hDP (α := Fin K) WinnerCorrect 1 d = phiW (zW d) := by
  haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hne := pairs_nonempty hK
  have hval : ∀ x ∈ pairs K, hGain d x.1 x.2 * hDP (α := Fin K) WinnerCorrect 0 (addNet d x.1 x.2)
      + hGain d x.2 x.1 * hDP (α := Fin K) WinnerCorrect 0 (addNet d x.2 x.1)
      = univ.sup' univ_nonempty (pW d x.1 x.2) + univ.sup' univ_nonempty (pW d x.2 x.1) := by
    intro x hx
    have hx' := mem_pairs.1 hx
    simp only [hDP, hLeaf]
    congr 1
    · rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun t => hGain d x.1 x.2 * t)
        (fun a b => (Nat.mul_max_mul_left _ a b).symm)]
      exact Finset.sup'_congr _ rfl (fun y _ => hGain_mul_zW hd hx' y)
    · rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun t => hGain d x.2 x.1 * t)
        (fun a b => (Nat.mul_max_mul_left _ a b).symm)]
      exact Finset.sup'_congr _ rfl (fun y _ => hGain_mul_zW hd (Ne.symm hx') y)
  simp only [hDP.eq_2, hne, dite_true]
  rw [Finset.sup'_congr hne rfl hval]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun x hx => ?_)
    have hx' := mem_pairs.1 hx
    exact sum_sup'_le_phi hK (zW d) _ _ (pW_add d hx') (pW_le d _ _) (pW_le d _ _)
  · refine Finset.sup_le (fun x hx => ?_)
    have hx' := mem_pairs.1 hx
    refine le_trans ?_ (Finset.le_sup' (fun x : Fin K × Fin K =>
      univ.sup' univ_nonempty (pW d x.1 x.2) + univ.sup' univ_nonempty (pW d x.2 x.1)) hx)
    have h1 : 2 * zW d x.1 ≤ univ.sup' univ_nonempty (pW d x.1 x.2) := by
      rw [← pW_top d hx']; exact Finset.le_sup' _ (mem_univ _)
    have h2 : zW d x.1 ≤ univ.sup' univ_nonempty (pW d x.2 x.1) := by
      rw [← pW_bot d hx']; exact Finset.le_sup' _ (mem_univ _)
    have h3 : 2 * zW d x.2 ≤ univ.sup' univ_nonempty (pW d x.2 x.1) := by
      rw [← pW_top d (Ne.symm hx')]; exact Finset.le_sup' _ (mem_univ _)
    have := max_le h2 h3
    omega

end NoisyTournament

namespace NoisyTournament.Impl

open Finset NoisyTournament

lemma ofFn_get! {n : ℕ} {β : Type} [Inhabited β] (f : Fin n → β) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos (Array.ofFn f) i.val (by simp)]
  simp

lemma mem_pairsNeList {K : ℕ} {x : Fin K × Fin K} : x ∈ pairsNeList K ↔ x.1 ≠ x.2 := by
  obtain ⟨i, j⟩ := x
  simp [pairsNeList]

lemma toFinset_pairsNeList (K : ℕ) : (pairsNeList K).toFinset = pairs K := by
  ext x; simp [mem_pairsNeList, mem_pairs]

lemma antisym_of_antisymA {K : ℕ} {a : St} (h : antisymA K a = true) : Antisymm (toNet K a) := by
  simp only [antisymA, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  intro i j
  exact h i j

/-- Base evaluator for winner at `r = 1` (last-game lemma). -/
def baseW1 (K : ℕ) : St → Option ℕ := phiA K (rankTable K)

lemma baseW1_spec (K : ℕ) (hK : 2 ≤ K) : ∀ a : St, a.size = K * K → ∀ v, baseW1 K a = some v →
    haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    v = hDP (α := Fin K) WinnerCorrect 1 (toNet K a) := by
  intro a _ v h
  simp only [baseW1, phiA] at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  rw [← h, hDP_W_one hK _ (antisym_of_antisymA hs)]
  simp only [phiOf, phiW, listMax_eq_sup, toFinset_pairsNeList]
  refine Finset.sup_congr rfl (fun x _ => ?_)
  rw [ofFn_get!, ofFn_get!, zsumA_eq, zsumA_eq]
  rfl

end NoisyTournament.Impl
