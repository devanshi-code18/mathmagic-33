import MM33P3.Poset.Sum

/-!
# Pairing first: `g(2k + m) ≥ k + g(k) + f(Y_k + A_m)`

Pair the players `x i`, `y i` (`k` free games: each pair is swapped by an automorphism, L3),
then run an optimal strategy for `g(k)` on the winners `y i` only (the pendants `x i` never
create a relation between winners, so every game stays non-redundant), and finish from the
resulting poset, which up to relabelling is always `Y_k + A_m`: the winners form a chain
`y 0 < y 1 < … < y (k-1)`, each `x i` lies below its own `y i`, and the `m` extra players are
free.

Main results:
* `canReach_lift`: a strategy on a subset of the players lifts (strategy-lifting lemma).
* `gNR_pairs_ge`: `k + g(k) + f(Y_k + A_m) ≤ g(2k + m)` for all `k, m`.
-/

namespace NoisyTournament.Q2

open Finset NoisyTournament.LB NoisyTournament.P3

/-! ### Lifting a strategy played on a subset of the players -/

section Lift

variable {K k : ℕ}

open Classical in
/-- Orders in `E0` whose restriction to the players `π i` follows some order in `S`. -/
noncomputable def liftSet (E0 : Finset (Equiv.Perm (Fin K))) (π : Fin k → Fin K)
    (S : Finset (Equiv.Perm (Fin k))) : Finset (Equiv.Perm (Fin K)) :=
  E0.filter fun σ => ∃ τ ∈ S, ∀ i j, σ (π i) < σ (π j) ↔ τ i < τ j

theorem mem_liftSet {E0 : Finset (Equiv.Perm (Fin K))} {π : Fin k → Fin K}
    {S : Finset (Equiv.Perm (Fin k))} {σ : Equiv.Perm (Fin K)} :
    σ ∈ liftSet E0 π S ↔ σ ∈ E0 ∧ ∃ τ ∈ S, ∀ i j, σ (π i) < σ (π j) ↔ τ i < τ j := by
  classical
  simp [liftSet]

theorem liftSet_filter (E0 : Finset (Equiv.Perm (Fin K))) (π : Fin k → Fin K)
    (S : Finset (Equiv.Perm (Fin k))) (i j : Fin k) :
    liftSet E0 π (S.filter fun τ => τ i < τ j) =
      (liftSet E0 π S).filter fun σ => σ (π i) < σ (π j) := by
  ext σ
  simp only [mem_liftSet, mem_filter]
  constructor
  · rintro ⟨h0, τ, ⟨hτ, hij⟩, hag⟩
    exact ⟨⟨h0, τ, hτ, hag⟩, (hag i j).2 hij⟩
  · rintro ⟨⟨h0, τ, hτ, hag⟩, hij⟩
    exact ⟨h0, τ, ⟨hτ, (hag i j).1 hij⟩, hag⟩

theorem liftSet_mono (E0 : Finset (Equiv.Perm (Fin K))) (π : Fin k → Fin K)
    {S S' : Finset (Equiv.Perm (Fin k))} (h : S ⊆ S') : liftSet E0 π S ⊆ liftSet E0 π S' := by
  intro σ hσ
  rw [mem_liftSet] at hσ ⊢
  obtain ⟨h0, τ, hτ, hag⟩ := hσ
  exact ⟨h0, τ, h hτ, hag⟩

/-- **Strategy lifting.** A non-redundant strategy of depth `k₁` on the players `π i` (from the
order set `S`), followed from every lifted total order by a strategy of depth `k₂`, is a strategy
of depth `k₁ + k₂` on the lifted set. -/
theorem canReach_lift (E0 : Finset (Equiv.Perm (Fin K))) (π : Fin k → Fin K) (k₂ : ℕ) :
    ∀ (k₁ : ℕ) (S : Finset (Equiv.Perm (Fin k))), canReach S k₁ →
      (∀ τ ∈ S, canReach (liftSet E0 π {τ}) k₂) → canReach (liftSet E0 π S) (k₁ + k₂)
  | 0, S, hS, hleaf => by
      obtain ⟨τ, hτ⟩ := hS
      rw [zero_add]
      exact canReach_superset (liftSet_mono E0 π (singleton_subset_iff.2 hτ)) (hleaf τ hτ)
  | k₁ + 1, S, ⟨i, j, h1, h2⟩, hleaf => by
      have e : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
      rw [e]
      refine ⟨π i, π j, ?_, ?_⟩
      · rw [← liftSet_filter]
        exact canReach_lift E0 π k₂ k₁ _ h1 fun τ hτ => hleaf τ (mem_of_mem_filter τ hτ)
      · rw [← liftSet_filter]
        exact canReach_lift E0 π k₂ k₁ _ h2 fun τ hτ => hleaf τ (mem_of_mem_filter τ hτ)

end Lift

/-! ### Relabelling a relation -/

section Relabel

variable {K : ℕ}

/-- `σ` extends `r ∘ R` iff `σ R⁻¹` extends `r`. -/
theorem mem_Ext_comp (r : Fin K → Fin K → Prop) (R : Equiv.Perm (Fin K))
    (σ : Equiv.Perm (Fin K)) :
    σ ∈ Ext (fun u v => r (R u) (R v)) ↔ σ * R⁻¹ ∈ Ext r := by
  rw [mem_Ext, mem_Ext]
  constructor
  · intro h a b hab
    have := h (R⁻¹ a) (R⁻¹ b) (by simpa using hab)
    simpa using this
  · intro h u v huv
    have := h (R u) (R v) huv
    simpa using this

theorem Ext_comp (r : Fin K → Fin K → Prop) (R : Equiv.Perm (Fin K)) :
    Ext (fun u v => r (R u) (R v)) = univ.filter fun σ => σ * R⁻¹ ∈ Ext r := by
  ext σ
  rw [mem_Ext_comp]
  simp

end Relabel

/-! ### Pairs, pendants and the poset `Y_k + A_m` -/

section Pairs

variable {k : ℕ}

/-- The loser `x i` of pair `i` (players `0 … k-1` of `Fin (k + k + m)`). -/
def xx (m : ℕ) (i : Fin k) : Fin (k + k + m) := Fin.castAdd m (Fin.castAdd k i)

/-- The winner `y i` of pair `i` (players `k … 2k-1`); players `2k …` are the `m` extra ones. -/
def yy (m : ℕ) (i : Fin k) : Fin (k + k + m) := Fin.castAdd m (Fin.natAdd k i)

theorem xx_val (m : ℕ) (i : Fin k) : (xx m i).val = i.val := rfl

theorem yy_val (m : ℕ) (i : Fin k) : (yy m i).val = k + i.val := rfl

theorem xx_inj {m : ℕ} {i j : Fin k} : xx m i = xx m j ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (by simpa [Fin.ext_iff, xx_val] using h)
  · rintro rfl; rfl

theorem yy_inj {m : ℕ} {i j : Fin k} : yy m i = yy m j ↔ i = j := by
  constructor
  · intro h
    have := congrArg Fin.val h
    rw [yy_val, yy_val] at this
    exact Fin.ext (by omega)
  · rintro rfl; rfl

theorem xx_ne_yy (m : ℕ) (i j : Fin k) : xx m i ≠ yy m j := by
  intro h
  have := congrArg Fin.val h
  rw [xx_val, yy_val] at this
  have := i.isLt
  omega

/-- The pairs in `J` have been played (`x i < y i` for `i ∈ J`); nothing else is known. -/
def pend (m : ℕ) (J : Finset (Fin k)) (u v : Fin (k + k + m)) : Prop :=
  ∃ i ∈ J, u = xx m i ∧ v = yy m i

theorem pend_empty (m : ℕ) : pend m (∅ : Finset (Fin k)) = fun _ _ => False := by
  funext u v
  simp [pend]

theorem pend_insert (m : ℕ) (J : Finset (Fin k)) (i : Fin k) :
    addEdge (pend m J) (xx m i) (yy m i) = pend m (insert i J) := by
  funext u v
  apply propext
  simp only [addEdge, pend, mem_insert]
  constructor
  · rintro (⟨j, hj, hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨j, Or.inr hj, hu, hv⟩
    · exact ⟨i, Or.inl rfl, hu, hv⟩
  · rintro ⟨j, hj | hj, hu, hv⟩
    · subst hj; exact Or.inr ⟨hu, hv⟩
    · exact Or.inl ⟨j, hj, hu, hv⟩

theorem pend_nonempty (m : ℕ) (J : Finset (Fin k)) : (Ext (pend m J)).Nonempty := by
  refine Ext_nonempty_of_potential (fun u => if u.val < k then 0 else 1) ?_
  rintro u v ⟨i, -, rfl, rfl⟩
  have := i.isLt
  simp [xx_val, yy_val, this]

theorem pend_swap_fwd {m : ℕ} {J : Finset (Fin k)} {i : Fin k} (hi : i ∉ J)
    {u v : Fin (k + k + m)} (h : pend m J u v) :
    pend m J (Equiv.swap (xx m i) (yy m i) u) (Equiv.swap (xx m i) (yy m i) v) := by
  obtain ⟨j, hj, rfl, rfl⟩ := h
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  refine ⟨j, hj, ?_, ?_⟩
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hji (xx_inj.1 e)) (xx_ne_yy m j i)]
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => xx_ne_yy m i j e.symm) (fun e => hji (yy_inj.1 e))]

theorem pend_aut {m : ℕ} {J : Finset (Fin k)} {i : Fin k} (hi : i ∉ J) (u v : Fin (k + k + m)) :
    pend m J (Equiv.swap (xx m i) (yy m i) u) (Equiv.swap (xx m i) (yy m i) v) ↔ pend m J u v := by
  constructor
  · intro h
    have := pend_swap_fwd hi h
    simpa using this
  · exact pend_swap_fwd hi

/-- Playing the remaining pairs costs nothing (L3 once per pair). -/
theorem fR_pend_ge (m : ℕ) : ∀ (n : ℕ) (J : Finset (Fin k)), (univ \ J).card = n →
    n + fR (pend m (univ : Finset (Fin k))) ≤ fR (pend m J)
  | 0, J, hn => by
      have hJ : J = univ := by
        rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
        exact univ_subset_iff.1 hn
      subst hJ
      simp
  | n + 1, J, hn => by
      obtain ⟨i, hi⟩ : (univ \ J).Nonempty := card_pos.1 (by omega)
      have hiJ : i ∉ J := (mem_sdiff.1 hi).2
      have hcard : (univ \ insert i J).card = n := by
        rw [sdiff_insert, card_erase_of_mem hi, hn]
        rfl
      have ih := fR_pend_ge m n (insert i J) hcard
      have hne : (Ext (addEdge (pend m J) (xx m i) (yy m i))).Nonempty := by
        rw [pend_insert]; exact pend_nonempty m _
      have hsw := (fR_swap (Equiv.swap (xx m i) (yy m i)) (pend_aut hiJ)
        (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) hne).2
      rw [pend_insert] at hsw
      omega

/-- Pairing all players first: `k + f(all pairs played) ≤ g(2k + m)`. -/
theorem gNR_ge_pend (m : ℕ) : k + fR (pend m (univ : Finset (Fin k))) ≤ gNR (k + k + m) := by
  have := fR_pend_ge (k := k) m k ∅ (by simp)
  rwa [pend_empty, fR_antichain] at this

/-- All pairs played and the winners in the order `τ`. -/
def Ytau (m : ℕ) (τ : Equiv.Perm (Fin k)) (u v : Fin (k + k + m)) : Prop :=
  pend m univ u v ∨ ∃ i j, u = yy m i ∧ v = yy m j ∧ τ i < τ j

/-- `Y_k + A_m`: winners `y 0 < … < y (k-1)`, each `x i < y i`, `m` free extra players. -/
def Ypend (k m : ℕ) : Fin (k + k + m) → Fin (k + k + m) → Prop :=
  Ytau m (1 : Equiv.Perm (Fin k))

theorem Ypend_nonempty (k m : ℕ) : (Ext (Ypend k m)).Nonempty := by
  refine Ext_nonempty_of_potential (fun u => if u.val < k then 0 else u.val + 1) ?_
  rintro u v (⟨i, -, rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
  · have := i.isLt
    simp [xx_val, yy_val, this]
  · have hij' : i < j := by simpa using hij
    have : i.val < j.val := hij'
    simp [yy_val]
    omega

theorem liftSet_single (m : ℕ) (τ : Equiv.Perm (Fin k)) :
    liftSet (Ext (pend m univ)) (yy m) {τ} = Ext (Ytau m τ) := by
  ext σ
  rw [mem_liftSet, mem_Ext, mem_Ext]
  simp only [mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨h0, hag⟩ u v (h | ⟨i, j, rfl, rfl, hij⟩)
    · exact h0 u v h
    · exact (hag i j).2 hij
  · intro h
    refine ⟨fun u v huv => h u v (Or.inl huv), fun i j => ⟨fun hlt => ?_, fun hlt => h _ _
      (Or.inr ⟨i, j, rfl, rfl, hlt⟩)⟩⟩
    rcases lt_trichotomy (τ i) (τ j) with hc | hc | hc
    · exact hc
    · have : i = j := τ.injective hc
      subst this
      exact absurd hlt (lt_irrefl _)
    · have := h _ _ (Or.inr ⟨j, i, rfl, rfl, hc⟩)
      exact absurd (hlt.trans this) (lt_irrefl _)

/-- The blockwise relabelling `x i ↦ x (τ i)`, `y i ↦ y (τ i)`. -/
def Rτ (m : ℕ) (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + k + m)) :=
  sumPerm (sumPerm τ τ) (1 : Equiv.Perm (Fin m))

@[simp] theorem Rτ_xx (m : ℕ) (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    Rτ m τ (xx m i) = xx m (τ i) := by
  unfold Rτ xx
  rw [sumPerm_left, sumPerm_left]

@[simp] theorem Rτ_yy (m : ℕ) (τ : Equiv.Perm (Fin k)) (i : Fin k) :
    Rτ m τ (yy m i) = yy m (τ i) := by
  unfold Rτ yy
  rw [sumPerm_left, sumPerm_right]

theorem Ytau_iff (m : ℕ) (τ : Equiv.Perm (Fin k)) (u v : Fin (k + k + m)) :
    Ytau m τ u v ↔ Ypend k m (Rτ m τ u) (Rτ m τ v) := by
  constructor
  · rintro (⟨i, -, rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
    · exact Or.inl ⟨τ i, mem_univ _, Rτ_xx m τ i, Rτ_yy m τ i⟩
    · exact Or.inr ⟨τ i, τ j, Rτ_yy m τ i, Rτ_yy m τ j, by simpa using hij⟩
  · rintro (⟨i, -, hu, hv⟩ | ⟨i, j, hu, hv, hij⟩)
    · refine Or.inl ⟨τ.symm i, mem_univ _, ?_, ?_⟩
      · apply (Rτ m τ).injective; rw [hu, Rτ_xx]; simp
      · apply (Rτ m τ).injective; rw [hv, Rτ_yy]; simp
    · refine Or.inr ⟨τ.symm i, τ.symm j, ?_, ?_, ?_⟩
      · apply (Rτ m τ).injective; rw [hu, Rτ_yy]; simp
      · apply (Rτ m τ).injective; rw [hv, Rτ_yy]; simp
      · simpa using hij

theorem Ext_Ytau (m : ℕ) (τ : Equiv.Perm (Fin k)) :
    Ext (Ytau m τ) = univ.filter fun σ => σ * (Rτ m τ)⁻¹ ∈ Ext (Ypend k m) := by
  have : Ytau m τ = fun u v => Ypend k m (Rτ m τ u) (Rτ m τ v) := by
    funext u v; exact propext (Ytau_iff m τ u v)
  rw [this, Ext_comp]

/-- After the pairs, sorting the winners optimally and finishing on `Y_k + A_m`. -/
theorem fR_pend_ge_lift (m : ℕ) :
    gNR k + fR (Ypend k m) ≤ fR (pend m (univ : Finset (Fin k))) := by
  apply le_fE_of_canReach
  have hY : canReach (Ext (Ypend k m)) (fR (Ypend k m)) := canReach_fE (Ypend_nonempty k m)
  have hleaf : ∀ τ ∈ (univ : Finset (Equiv.Perm (Fin k))),
      canReach (liftSet (Ext (pend m univ)) (yy m) {τ}) (fR (Ypend k m)) := by
    intro τ _
    rw [liftSet_single, Ext_Ytau]
    exact canReach_relabel _ hY
  have := canReach_lift (Ext (pend m univ)) (yy m) _ (gNR k) univ
    (canReach_univ_iff.2 le_rfl) hleaf
  exact canReach_superset (filter_subset _ _) this

/-- **Pairing first.** `k + g(k) + f(Y_k + A_m) ≤ g(2k + m)`: play `k` disjoint pairs (free),
sort the `k` winners optimally, then finish optimally on `Y_k + A_m`. -/
theorem gNR_pairs_ge (k m : ℕ) : k + gNR k + fR (Ypend k m) ≤ gNR (k + k + m) := by
  have h1 := gNR_ge_pend (k := k) m
  have h2 := fR_pend_ge_lift (k := k) m
  omega

end Pairs

end NoisyTournament.Q2
