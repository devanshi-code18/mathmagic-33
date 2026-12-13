import NoisyTournaments.Fast

/-!
# Last-game lemma for the ranking objective, in integer DP form

For an antisymmetric net state `d` with one game left,
`hDP R 1 d = max_{τ ≠ τ'} (2 w_τ + max(w_τ, 2 w_τ'))`, `w_τ = 2^{agree τ d}`
(the optimal last game separates the two most likely orders).
-/

namespace NoisyTournament

open Finset

variable {K : ℕ}

/-- `Φ_R(w) = max over ordered pairs of distinct orders of 2 w_τ + max(w_τ, 2 w_τ')`. -/
def phiR (w : Equiv.Perm (Fin K) → ℕ) : ℕ :=
  (univ : Finset (Equiv.Perm (Fin K))).offDiag.sup (fun x => 2 * w x.1 + max (w x.1) (2 * w x.2))

lemma exists_disagree {τ τ' : Equiv.Perm (Fin K)} (h : τ ≠ τ') :
    ∃ i j, Better τ i j ∧ Better τ' j i := by
  by_contra hne
  push_neg at hne
  apply h
  have hmono : StrictMono (fun a => τ' (τ.symm a)) := by
    intro a b hab
    have h1 : Better τ (τ.symm a) (τ.symm b) := by simpa [Better] using hab
    have h2 := hne _ _ h1
    simp only [Better, not_lt] at h2
    refine lt_of_le_of_ne h2 (fun heq => ?_)
    have := τ'.injective heq
    have := congrArg τ this
    simp at this
    exact absurd this (ne_of_lt hab)
  have hsurj : Function.Surjective (fun a => τ' (τ.symm a)) :=
    (τ.symm.trans τ').surjective
  let e := StrictMono.orderIsoOfSurjective _ hmono hsurj
  have he : e = OrderIso.refl (Fin K) := Subsingleton.elim _ _
  ext x
  have := DFunLike.congr_fun he (τ x)
  simp only [e, StrictMono.coe_orderIsoOfSurjective, Equiv.symm_apply_apply, OrderIso.refl_apply] at this
  rw [this]

/-- `pR_τ = 2^{agree τ d} · (2 if i above j else 1)`. -/
def pR (d : Net K) (i j : Fin K) (τ : Equiv.Perm (Fin K)) : ℕ :=
  2 ^ agree τ d * (if Better τ i j then 2 else 1)

lemma pR_add (d : Net K) {i j : Fin K} (hij : i ≠ j) (τ : Equiv.Perm (Fin K)) :
    pR d i j τ + pR d j i τ = 3 * 2 ^ agree τ d := by
  have hsw := better_swap (σ := τ) hij
  simp only [pR]
  by_cases hb : Better τ i j
  · have : ¬ Better τ j i := fun h => hsw.1 h hb
    simp only [hb, this, if_true, if_false]; ring
  · have : Better τ j i := hsw.2 hb
    simp only [hb, this, if_true, if_false]; ring

lemma pR_le (d : Net K) (i j : Fin K) (τ : Equiv.Perm (Fin K)) :
    pR d i j τ ≤ 2 * 2 ^ agree τ d := by
  simp only [pR]; split_ifs <;> omega

lemma sum_sup'_le_phiG {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hpart : ∀ y : ι, ∃ y', y' ≠ y) (Z P Q : ι → ℕ) (hPQ : ∀ y, P y + Q y = 3 * Z y)
    (hP : ∀ y, P y ≤ 2 * Z y) (hQ : ∀ y, Q y ≤ 2 * Z y) :
    univ.sup' univ_nonempty P + univ.sup' univ_nonempty Q
      ≤ (univ : Finset ι).offDiag.sup (fun x => 2 * Z x.1 + max (Z x.1) (2 * Z x.2)) := by
  obtain ⟨y1, -, h1⟩ := Finset.exists_mem_eq_sup' univ_nonempty P
  obtain ⟨y2, -, h2⟩ := Finset.exists_mem_eq_sup' univ_nonempty Q
  rw [h1, h2]
  by_cases hy : y1 = y2
  · subst hy
    obtain ⟨y', hy'⟩ := hpart y1
    have hmem : (y1, y') ∈ (univ : Finset ι).offDiag := by simp [Finset.mem_offDiag, Ne.symm hy']
    have := Finset.le_sup (f := fun x : ι × ι => 2 * Z x.1 + max (Z x.1) (2 * Z x.2)) hmem
    simp only at this
    have := hPQ y1
    have := le_max_left (Z y1) (2 * Z y')
    omega
  · have hmem : (y1, y2) ∈ (univ : Finset ι).offDiag := by simp [Finset.mem_offDiag, hy]
    have := Finset.le_sup (f := fun x : ι × ι => 2 * Z x.1 + max (Z x.1) (2 * Z x.2)) hmem
    simp only at this
    have := hP y1
    have := hQ y2
    have := le_max_right (Z y1) (2 * Z y2)
    omega

lemma hLeaf_R_eq (d : Net K) :
    hLeaf (α := Equiv.Perm (Fin K)) RankCorrect d
      = univ.sup' univ_nonempty (fun τ : Equiv.Perm (Fin K) => 2 ^ agree τ d) := by
  simp only [hLeaf]
  refine Finset.sup'_congr _ rfl (fun τ _ => ?_)
  rw [Finset.sum_eq_single τ]
  · rw [if_pos (show RankCorrect τ τ from rfl)]
  · intro b _ hb; exact if_neg (show ¬ RankCorrect τ b from Ne.symm hb)
  · simp

/-- **Ranking last-game lemma** (integer form, `p = 2/3`). -/
theorem hDP_R_one (hK : 2 ≤ K) (d : Net K) (hd : Antisymm d) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect 1 d = phiR (fun τ => 2 ^ agree τ d) := by
  have hne := pairs_nonempty hK
  have hval : ∀ x ∈ pairs K, hGain d x.1 x.2 * hDP (α := Equiv.Perm (Fin K)) RankCorrect 0 (addNet d x.1 x.2)
      + hGain d x.2 x.1 * hDP (α := Equiv.Perm (Fin K)) RankCorrect 0 (addNet d x.2 x.1)
      = univ.sup' univ_nonempty (pR d x.1 x.2) + univ.sup' univ_nonempty (pR d x.2 x.1) := by
    intro x hx
    have hx' := mem_pairs.1 hx
    simp only [hDP, hLeaf_R_eq]
    congr 1
    · rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun t => hGain d x.1 x.2 * t)
        (fun a b => (Nat.mul_max_mul_left _ a b).symm)]
      exact Finset.sup'_congr _ rfl (fun τ _ => hGain_mul_pow_agree hd hx' τ)
    · rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun t => hGain d x.2 x.1 * t)
        (fun a b => (Nat.mul_max_mul_left _ a b).symm)]
      exact Finset.sup'_congr _ rfl (fun τ _ => hGain_mul_pow_agree hd (Ne.symm hx') τ)
  have hpart : ∀ τ : Equiv.Perm (Fin K), ∃ τ', τ' ≠ τ := by
    intro τ
    let s : Equiv.Perm (Fin K) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    by_cases h : τ = 1
    · refine ⟨s, fun hs => ?_⟩
      have := congrArg (fun f : Equiv.Perm (Fin K) => f ⟨0, by omega⟩) (hs.trans h)
      simp [s, Equiv.swap_apply_left, Fin.ext_iff] at this
    · exact ⟨1, Ne.symm h⟩
  simp only [hDP.eq_2, hne, dite_true]
  rw [Finset.sup'_congr hne rfl hval]
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun x hx => ?_)
    have hx' := mem_pairs.1 hx
    exact sum_sup'_le_phiG hpart (fun τ => 2 ^ agree τ d) _ _ (pR_add d hx') (pR_le d _ _) (pR_le d _ _)
  · refine Finset.sup_le (fun x hx => ?_)
    rw [Finset.mem_offDiag] at hx
    obtain ⟨i, j, hij, hji⟩ := exists_disagree hx.2.2
    have hne' : i ≠ j := by
      intro h; subst h; exact lt_irrefl _ hij
    have hmem : (i, j) ∈ pairs K := mem_pairs.2 hne'
    refine le_trans ?_ (Finset.le_sup' (fun x : Fin K × Fin K =>
      univ.sup' univ_nonempty (pR d x.1 x.2) + univ.sup' univ_nonempty (pR d x.2 x.1)) hmem)
    have h1 : 2 * 2 ^ agree x.1 d ≤ univ.sup' univ_nonempty (pR d i j) := by
      have : pR d i j x.1 = 2 * 2 ^ agree x.1 d := by simp [pR, hij, mul_comm]
      rw [← this]; exact Finset.le_sup' _ (mem_univ _)
    have h2 : 2 ^ agree x.1 d ≤ univ.sup' univ_nonempty (pR d j i) := by
      have hnb : ¬ Better x.1 j i := fun h => (better_swap (σ := x.1) hne').1 h hij
      have : pR d j i x.1 = 2 ^ agree x.1 d := by simp [pR, hnb]
      rw [← this]; exact Finset.le_sup' _ (mem_univ _)
    have h3 : 2 * 2 ^ agree x.2 d ≤ univ.sup' univ_nonempty (pR d j i) := by
      have : pR d j i x.2 = 2 * 2 ^ agree x.2 d := by simp [pR, hji, mul_comm]
      rw [← this]; exact Finset.le_sup' _ (mem_univ _)
    have := max_le h2 h3
    change 2 * 2 ^ agree x.1 d + max (2 ^ agree x.1 d) (2 * 2 ^ agree x.2 d)
      ≤ univ.sup' univ_nonempty (pR d i j) + univ.sup' univ_nonempty (pR d j i)
    omega

end NoisyTournament

namespace NoisyTournament.Impl

variable {K : ℕ}

open Finset NoisyTournament

lemma top2_spec {ι : Type} [DecidableEq ι] (w : ι → ℕ) :
    ∀ L : List ι, L.Nodup →
      (top2 (L.map w)).2 = L.toFinset.sup w ∧
      (top2 (L.map w)).1 = L.toFinset.offDiag.sup (fun x => w x.1 + w x.2) := by
  intro L
  induction L with
  | nil => intro _; simp [top2]
  | cons a L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hnd⟩ := hnd
    obtain ⟨h2, h1⟩ := ih hnd
    have ha' : a ∉ L.toFinset := by simpa using ha
    simp only [List.map_cons, top2, List.toFinset_cons, Finset.sup_insert]
    refine ⟨by rw [h2], ?_⟩
    rw [Finset.offDiag_insert ha', Finset.sup_union, Finset.sup_union, h1]
    by_cases hL : L = []
    · subst hL; simp
    · have hne : L.toFinset.Nonempty := by
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil L hL
        exact ⟨b, by simpa using hb⟩
      have e1 : ({a} ×ˢ L.toFinset).sup (fun x : ι × ι => w x.1 + w x.2) = w a + L.toFinset.sup w := by
        rw [Finset.sup_product_left, Finset.sup_singleton, ← Finset.sup'_eq_sup hne,
          ← Finset.sup'_eq_sup hne]
        rw [Finset.apply_sup'_eq_sup'_comp hne (fun t => w a + t) (fun x y => (Nat.add_max_add_left _ x y).symm)]
        rfl
      have e2 : (L.toFinset ×ˢ {a}).sup (fun x : ι × ι => w x.1 + w x.2) = w a + L.toFinset.sup w := by
        rw [Finset.sup_product_left]
        simp only [Finset.sup_singleton]
        rw [← Finset.sup'_eq_sup hne, ← Finset.sup'_eq_sup hne,
          Finset.apply_sup'_eq_sup'_comp hne (fun t => w a + t) (fun x y => (Nat.add_max_add_left _ x y).symm)]
        refine Finset.sup'_congr _ rfl (fun b _ => ?_)
        simp only [Function.comp_apply]; ring
      have hLe : (L.map w).isEmpty = false := by
        cases L with
        | nil => exact absurd rfl hL
        | cons _ _ => rfl
      simp only [hLe, Bool.false_eq_true, if_false, e1, e2, h2]
      rw [max_assoc, max_self]

lemma phiR_eq_top2 (hK : 2 ≤ K) (w : Equiv.Perm (Fin K) → ℕ) :
    phiR w = max (3 * (univ : Finset (Equiv.Perm (Fin K))).sup w)
      (2 * (univ : Finset (Equiv.Perm (Fin K))).offDiag.sup (fun x => w x.1 + w x.2)) := by
  have hpart : ∀ τ : Equiv.Perm (Fin K), ∃ τ', τ' ≠ τ := by
    intro τ
    let s : Equiv.Perm (Fin K) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    by_cases h : τ = 1
    · refine ⟨s, fun hs => ?_⟩
      have := congrArg (fun f : Equiv.Perm (Fin K) => f ⟨0, by omega⟩) (hs.trans h)
      simp [s, Equiv.swap_apply_left, Fin.ext_iff] at this
    · exact ⟨1, Ne.symm h⟩
  apply le_antisymm
  · refine Finset.sup_le (fun x hx => ?_)
    rw [Finset.mem_offDiag] at hx
    have h1 := Finset.le_sup (f := w) (mem_univ x.1)
    have h2 : w x.1 + w x.2 ≤ (univ : Finset (Equiv.Perm (Fin K))).offDiag.sup (fun x => w x.1 + w x.2) :=
      Finset.le_sup (f := fun x : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) => w x.1 + w x.2)
        (Finset.mem_offDiag.2 hx)
    rcases le_total (w x.1) (2 * w x.2) with h | h
    · rw [max_eq_right h]
      exact le_trans (by omega) (le_max_right _ _)
    · rw [max_eq_left h]
      exact le_trans (by omega) (le_max_left _ _)
  · apply max_le
    · obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup _ univ_nonempty w
      obtain ⟨τ', hτ'⟩ := hpart τ
      have hmem : (τ, τ') ∈ (univ : Finset (Equiv.Perm (Fin K))).offDiag := by
        simp [Finset.mem_offDiag, Ne.symm hτ']
      have := Finset.le_sup (f := fun x : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
        2 * w x.1 + max (w x.1) (2 * w x.2)) hmem
      simp only at this
      rw [hτ]
      have := le_max_left (w τ) (2 * w τ')
      unfold phiR; omega
    · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup _
        (by obtain ⟨τ', hτ'⟩ := hpart 1
            exact ⟨(1, τ'), Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, Ne.symm hτ'⟩⟩)
        (fun x : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) => w x.1 + w x.2)
      rw [hxe]
      have h1 : 2 * w x.1 + max (w x.1) (2 * w x.2) ≤ phiR w :=
        Finset.le_sup (f := fun x : Equiv.Perm (Fin K) × Equiv.Perm (Fin K) =>
          2 * w x.1 + max (w x.1) (2 * w x.2)) hx
      have := le_max_right (w x.1) (2 * w x.2)
      omega

lemma phiRFast_spec (K : ℕ) (hK : 2 ≤ K) : ∀ a : St, a.size = K * K → ∀ v,
    phiRFast K (aboveTable K) a = some v →
    v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 1 (toNet K a) := by
  intro a ha v h
  simp only [phiRFast] at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  rw [← h, hDP_R_one hK _ (antisym_of_antisymA hs), phiR_eq_top2 hK]
  have hl : (aboveTable K).map (fun ab => 2 ^ (ab.foldl (fun s idx => s + (a.map Int.toNat)[idx]!) 0))
      = (permList K).map (fun τ => 2 ^ agree τ (toNet K a)) := by
    rw [aboveTable, List.map_map]
    refine List.map_congr_left (fun τ _ => ?_)
    simp only [Function.comp_apply, aboveSum_eq ha]
  rw [hl]
  obtain ⟨e2, e1⟩ := top2_spec (fun τ => 2 ^ agree τ (toNet K a)) (permList K) (permList_nodup K)
  rw [e1, e2, toFinset_permList]

end NoisyTournament.Impl
