import MM33LD.Threshold

/-!
# K = 3 liar sorting: `N_3(e) = 3e + 3` (Theorems 4 and 4')

Upper bound: the min-margin strategy with MLE guesses (`mmTree N 0`) sorts against every pattern
of at most `e` upsets whenever `N ≥ 3e + 3` (Theorem 4). Lower bound: no strategy with
`N ≤ 3e + 2` games does (Theorem 4'). Both directions come from Theorem 6 with the payoff
"`S* ≥ N - 2e`" (decoded within `e` upsets), the D-process, and the walk count: in every
strategy tree, summed over all result sequences, the number of (order, sequence) pairs with
`S ≥ N - 2e` is the same (`6 · walk`).
-/

namespace MM33K3

open Finset NoisyTournament

variable {α : Type}

/-- the state at the leaf reached by outcome path `ω` -/
def finalW : {n : ℕ} → V3 → Strategy 3 α n → (Fin n → Bool) → V3
  | _, w, .leaf _, _ => w
  | _, w, .game i j _ a b, ω =>
      if ω 0 then finalW (w + res i j) a (Fin.tail ω) else finalW (w + res j i) b (Fin.tail ω)

lemma finalW_cons_true {n : ℕ} (w : V3) (i j : Fin 3) (h : i ≠ j) (a b : Strategy 3 α n)
    (ω : Fin n → Bool) :
    finalW w (Strategy.game i j h a b) (Fin.cons true ω) = finalW (w + res i j) a ω := by
  simp [finalW]

lemma finalW_cons_false {n : ℕ} (w : V3) (i j : Fin 3) (h : i ≠ j) (a b : Strategy 3 α n)
    (ω : Fin n → Bool) :
    finalW w (Strategy.game i j h a b) (Fin.cons false ω) = finalW (w + res j i) b ω := by
  simp [finalW]

lemma sum_paths' {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → Bool) → M) :
    ∑ ω, f ω = ∑ ω, f (Fin.cons true ω) + ∑ ω, f (Fin.cons false ω) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem TV_eq_sum {F : Type*} [Field F] (ψ : ℤ → F) :
    ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3), TV ψ w t = ∑ ω, ψ (top (finalW w t ω)) := by
  intro n t
  induction t with
  | leaf g => intro w; simp [TV, finalW]
  | @game n i j h a b iha ihb =>
    intro w
    rw [sum_paths]
    simp only [TV, finalW_cons_true, finalW_cons_false, iha, ihb]

/-- `S`-value at a leaf: start value + games − 2·upsets -/
theorem Sv_finalW (σ : Ord3) : ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3) (ω : Fin n → Bool),
    Sv σ (finalW w t ω) = Sv σ w + n - 2 * (t.upsets σ ω : ℤ) := by
  intro n t
  induction t with
  | leaf g => intro w ω; simp [finalW, Strategy.upsets]
  | @game n i j h a b iha ihb =>
    intro w ω
    have hji : Better σ j i ↔ ¬ Better σ i j := by
      have hne : σ i ≠ σ j := fun e => h (σ.injective e)
      simp only [Better]; omega
    by_cases h0 : ω 0 = true
    · simp only [finalW, Strategy.upsets, h0, ite_true, iha, Sv_add, Sv_res σ i j h]
      split_ifs <;> push_cast <;> ring
    · simp only [finalW, Strategy.upsets, h0, Bool.false_eq_true, ite_false, ihb, Sv_add,
        Sv_res σ j i (Ne.symm h)]
      split_ifs with h1 h2 <;> (try simp_all) <;> push_cast <;> ring

/-- in every strategy tree each order's `S`-value performs a `±1` walk over the paths -/
theorem sum_walk (f : ℤ → ℕ) (σ : Ord3) :
    ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3), ∑ ω, f (Sv σ (finalW w t ω)) = walk f n (Sv σ w) := by
  intro n t
  induction t with
  | leaf g => intro w; simp [finalW, walk]
  | @game n i j h a b iha ihb =>
    intro w
    rw [sum_paths']
    simp only [finalW_cons_true, finalW_cons_false, iha, ihb, walk, Sv_add, Sv_res σ i j h,
      Sv_res σ j i (Ne.symm h)]
    have hji : Better σ j i ↔ ¬ Better σ i j := by
      have hne : σ i ≠ σ j := fun e => h (σ.injective e)
      simp only [Better]; omega
    by_cases hb : Better σ i j
    · have : ¬ Better σ j i := by rw [hji]; exact not_not.2 hb
      simp only [hb, this, ite_true, ite_false]; ring_nf
    · have : Better σ j i := hji.2 hb
      simp only [hb, this, ite_true, ite_false]; ring_nf

theorem Sv_guess_top : ∀ {n : ℕ} (t : Strategy 3 Ord3 n) (w : V3), IsMLE w t →
    ∀ ω, Sv (t.leafGuess ω) (finalW w t ω) = top (finalW w t ω) := by
  intro n t
  induction t with
  | leaf g =>
    intro w hm ω
    simp only [Strategy.leafGuess, finalW]
    exact le_antisymm (Sv_le_top g w) (by obtain ⟨σ, hσ⟩ := exists_Sv_top w; rw [← hσ]; exact hm σ)
  | @game n i j h a b iha ihb =>
    intro w ⟨ha, hb⟩ ω
    by_cases h0 : ω 0 = true
    · simp only [Strategy.leafGuess, finalW, h0, ite_true]; exact iha _ ha _
    · simp only [Strategy.leafGuess, finalW, h0, Bool.false_eq_true, ite_false]; exact ihb _ hb _

/-! ### counting -/

/-- payoff "decoded within `e` upsets": `S* ≥ N - 2e` -/
def psiE (N e : ℕ) (T : ℤ) : ℚ := if (N : ℤ) - 2 * e ≤ T then 1 else 0

lemma psiE_mono (N e : ℕ) : Monotone (psiE N e) := by
  intro T T' h; unfold psiE; split_ifs <;> (try norm_num) <;> omega

/-- number of orders with `S ≥ N - 2e` at state `w` -/
def nGood (N e : ℕ) (w : V3) : ℕ := (univ.filter (fun σ : Ord3 => (N : ℤ) - 2 * e ≤ Sv σ w)).card

lemma nGood_eq_sum (N e : ℕ) (w : V3) :
    (nGood N e w : ℚ) = ∑ σ : Ord3, ((ind ((N : ℤ) - 2 * e ≤ Sv σ w) : ℕ) : ℚ) := by
  simp only [nGood, ind, Finset.card_filter]; push_cast; rfl

/-- the total number of good (order, path) pairs is the same for every tree -/
theorem sum_nGood (N e : ℕ) (t : Strategy 3 α N) :
    ∑ ω, (nGood N e (finalW 0 t ω) : ℚ) =
      6 * (walk (fun u => ind ((N : ℤ) - 2 * e ≤ u)) N 0 : ℚ) := by
  simp only [nGood_eq_sum]
  rw [Finset.sum_comm]
  have : ∀ σ : Ord3, ∑ ω, ((ind ((N : ℤ) - 2 * e ≤ Sv σ (finalW 0 t ω)) : ℕ) : ℚ) =
      (walk (fun u => ind ((N : ℤ) - 2 * e ≤ u)) N 0 : ℚ) := by
    intro σ
    rw [← Nat.cast_sum]
    have := sum_walk (fun u => ind ((N : ℤ) - 2 * e ≤ u)) σ t 0
    rw [Sv_zero] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl (fun σ _ => this σ)]
  simp [Finset.card_univ, Fintype.card_perm]
  norm_num [Nat.factorial]

lemma psiE_le_nGood (N e : ℕ) (w : V3) : psiE N e (top w) ≤ nGood N e w := by
  unfold psiE
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := exists_Sv_top w
    have : 0 < nGood N e w := Finset.card_pos.2 ⟨σ, by simp only [mem_filter, mem_univ, true_and]; rw [hσ]; exact h⟩
    exact_mod_cast this
  · exact Nat.cast_nonneg _

/-- the D-process side: `Σ_leaves [top ≥ N - 2e] = VT`, and the same total `6 · walk` -/
lemma D_side (N e : ℕ) :
    VT (psiE N e) N 0 = ((DLeaves N 0).map (fun l => ((ind ((N : ℤ) - 2 * e ≤ l.a) : ℕ) : ℚ))).sum ∧
    ((DLeaves N 0).map (fun l => (sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u)) : ℚ))).sum =
      6 * (walk (fun u => ind ((N : ℤ) - 2 * e ≤ u)) N 0 : ℚ) := by
  constructor
  · rw [VT_eq_VR _ (psiE_mono N e) N 0 par_zero, VR_Dsum _ (psiE_mono N e) N 0 srtV_zero]
    congr 1; apply List.map_congr_left; intro l hl
    rw [top_srtV (DLeaves_inv N 0 srtV_zero l hl).1]; simp [psiE, ind]
  · have h := Dsum_sv6 (fun u => ind ((N : ℤ) - 2 * e ≤ u)) N 0
    have h' : (((DLeaves N 0).map (fun l => sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u)))).sum : ℚ) =
        ((sv6 0 (walk (fun u => ind ((N : ℤ) - 2 * e ≤ u)) N) : ℕ) : ℚ) := by rw [h]
    rw [Nat.cast_list_sum, List.map_map] at h'
    rw [show (fun l => (sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u)) : ℚ)) =
      (Nat.cast ∘ fun l => sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u))) from rfl, h']
    simp only [sv6, V3.zero_a, V3.zero_b, V3.zero_c, neg_zero]; push_cast; ring

lemma sv6_ge_top (v : ℤ) (l : V3) :
    ind (v ≤ l.a) ≤ sv6 l (fun u => ind (v ≤ u)) := by
  simp only [sv6]; omega

lemma list_sum_lt {β : Type*} (L : List β) (f g : β → ℚ) (hle : ∀ l ∈ L, f l ≤ g l)
    (hlt : ∃ l ∈ L, f l < g l) : (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => obtain ⟨l, hl, _⟩ := hlt; simp at hl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : ∀ l ∈ L, f l ≤ g l := fun l hl => hle l (List.mem_cons_of_mem a hl)
    by_cases ha : f a < g a
    · exact add_lt_add_of_lt_of_le ha (List.sum_le_sum hL)
    · obtain ⟨l, hl, hfl⟩ := hlt
      rcases List.mem_cons.1 hl with rfl | hl'
      · exact absurd hfl ha
      · exact add_lt_add_of_le_of_lt (hle a (List.mem_cons_self)) (ih hL ⟨l, hl', hfl⟩)

/-! ### Theorem 4: the upper bound -/

/-- **Theorem 4 (K = 3).** If `N ≥ 3e + 3`, the min-margin strategy with maximum-likelihood
guesses sorts 3 players correctly against every pattern of at most `e` upsets. -/
theorem k3_liar_upper (e N : ℕ) (hN : 3 * e + 3 ≤ N) : LiarSorts e (mmTree N 0) := by
  set t := mmTree N 0
  -- D-process: no non-leading coordinate reaches `N - 2e`
  obtain ⟨hD1, hD2⟩ := D_side N e
  have hDeq : ((DLeaves N 0).map (fun l => ((ind ((N : ℤ) - 2 * e ≤ l.a) : ℕ) : ℚ))).sum =
      ((DLeaves N 0).map (fun l => (sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u)) : ℚ))).sum := by
    congr 1; apply List.map_congr_left; intro l hl
    have hm := mid_bound N l hl
    obtain ⟨a1, a2, a3, -⟩ := (DLeaves_inv N 0 srtV_zero l hl).1
    congr 1
    simp only [sv6, ind]
    split_ifs <;> omega
  -- the min-margin tree attains `VT`
  have hA : ∑ ω, psiE N e (top (finalW 0 t ω)) = VT (psiE N e) N 0 := by
    rw [← TV_eq_sum, TV_eq_VT_of_IsMM _ (psiE_mono N e) t 0 par_zero (isMM_mmTree N 0)]
  have hsum : ∑ ω, psiE N e (top (finalW 0 t ω)) = ∑ ω, (nGood N e (finalW 0 t ω) : ℚ) := by
    rw [hA, hD1, hDeq, hD2, sum_nGood]
  have hpt : ∀ ω, psiE N e (top (finalW 0 t ω)) = nGood N e (finalW 0 t ω) := by
    have := (Finset.sum_eq_sum_iff_of_le (fun ω _ => psiE_le_nGood N e (finalW 0 t ω))).1 hsum
    intro ω; exact this ω (mem_univ ω)
  intro σ ω hσ
  have hle1 : nGood N e (finalW 0 t ω) ≤ 1 := by
    have := hpt ω
    unfold psiE at this
    split_ifs at this
    · exact_mod_cast this.symm.le
    · have h0 : (nGood N e (finalW 0 t ω) : ℚ) = 0 := this.symm
      exact_mod_cast h0.le.trans zero_le_one
  have hSσ : (N : ℤ) - 2 * e ≤ Sv σ (finalW 0 t ω) := by
    rw [Sv_finalW, Sv_zero]; push_cast; omega
  have hg := Sv_guess_top t 0 (isMLE_mmTree N 0) ω
  have hSg : (N : ℤ) - 2 * e ≤ Sv (t.leafGuess ω) (finalW 0 t ω) := by
    rw [hg]; exact hSσ.trans (Sv_le_top σ _)
  by_contra hne
  have : 1 < nGood N e (finalW 0 t ω) :=
    Finset.one_lt_card.2 ⟨t.leafGuess ω, by simp only [mem_filter, mem_univ, true_and]; exact hSg,
      σ, by simp only [mem_filter, mem_univ, true_and]; exact hSσ, hne⟩
  omega

/-! ### Theorem 4': the lower bound -/

/-- **Theorem 4' (K = 3).** If `N ≤ 3e + 2`, no strategy with `N` games sorts 3 players correctly
against every pattern of at most `e` upsets. -/
theorem k3_liar_lower (e N : ℕ) (hN : N ≤ 3 * e + 2) (t : Strategy 3 Ord3 N) :
    ¬ LiarSorts e t := by
  intro hL
  obtain ⟨hD1, hD2⟩ := D_side N e
  -- pointwise: at most one good order per leaf, and then the leader is good
  have hpt : ∀ ω, (nGood N e (finalW 0 t ω) : ℚ) ≤ psiE N e (top (finalW 0 t ω)) := by
    intro ω
    have hgood : ∀ σ, (N : ℤ) - 2 * e ≤ Sv σ (finalW 0 t ω) → σ = t.leafGuess ω := by
      intro σ hσ
      rw [Sv_finalW, Sv_zero] at hσ
      exact (hL σ ω (by push_cast at hσ; omega)).symm
    have hcard : nGood N e (finalW 0 t ω) ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [hgood a ha, hgood b hb]
    unfold psiE
    split_ifs with h
    · exact_mod_cast hcard
    · have : nGood N e (finalW 0 t ω) = 0 := by
        apply Finset.card_eq_zero.2
        apply Finset.filter_eq_empty_iff.2
        intro σ _ hσ
        exact h (hσ.trans (Sv_le_top σ _))
      simp [this]
  have h1 : ∑ ω, (nGood N e (finalW 0 t ω) : ℚ) ≤ VT (psiE N e) N 0 := by
    calc ∑ ω, (nGood N e (finalW 0 t ω) : ℚ) ≤ ∑ ω, psiE N e (top (finalW 0 t ω)) :=
          Finset.sum_le_sum (fun ω _ => hpt ω)
      _ = TV (psiE N e) 0 t := (TV_eq_sum _ t 0).symm
      _ ≤ VT (psiE N e) N 0 := TV_le_VT _ t 0
  rw [sum_nGood, hD1, ← hD2] at h1
  -- the D-process has a leaf with a non-leading coordinate `≥ N - 2e`
  have hstrict : ((DLeaves N 0).map (fun l => ((ind ((N : ℤ) - 2 * e ≤ l.a) : ℕ) : ℚ))).sum <
      ((DLeaves N 0).map (fun l => (sv6 l (fun u => ind ((N : ℤ) - 2 * e ≤ u)) : ℚ))).sum := by
    obtain ⟨l0, hl0, hb0⟩ : ∃ l ∈ DLeaves N 0, (N : ℤ) - 2 * e ≤ l.b := by
      rcases le_or_gt (2 * e) N with h2 | h2
      · obtain ⟨l, hl, hb⟩ := exists_leaf_mid N ((N : ℤ) - 2 * e) (by omega) (by omega) (by omega)
        exact ⟨l, hl, hb.ge⟩
      · refine ⟨adv N, adv_mem N, ?_⟩
        have := (DLeaves_inv N 0 srtV_zero _ (adv_mem N)).1
        obtain ⟨-, a2, a3, -⟩ := this
        omega
    apply list_sum_lt
    · intro l _
      exact_mod_cast sv6_ge_top _ l
    · refine ⟨l0, hl0, ?_⟩
      have : ind ((N : ℤ) - 2 * e ≤ l0.a) < sv6 l0 (fun u => ind ((N : ℤ) - 2 * e ≤ u)) := by
        simp only [sv6, ind, if_pos hb0]; split_ifs <;> omega
      exact_mod_cast this
  linarith

/-- **`N_3(e) = 3e + 3`.** Sorting 3 players against at most `e` upsets is possible with `N`
games iff `N ≥ 3e + 3`. -/
theorem k3_liarSortable_iff (e N : ℕ) : LiarSortable 3 e N ↔ 3 * e + 3 ≤ N := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    exact k3_liar_lower e N (by omega) t ht
  · intro h; exact ⟨mmTree N 0, k3_liar_upper e N h⟩

theorem k3_liarNumber (e : ℕ) : liarNumber 3 e = 3 * e + 3 := by
  unfold liarNumber
  apply le_antisymm
  · exact Nat.sInf_le ((k3_liarSortable_iff e _).2 le_rfl)
  · apply le_csInf ⟨3 * e + 3, (k3_liarSortable_iff e _).2 le_rfl⟩
    intro N hN
    exact (k3_liarSortable_iff e N).1 hN

end MM33K3
