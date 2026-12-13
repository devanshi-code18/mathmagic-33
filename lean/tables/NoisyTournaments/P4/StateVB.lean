import NoisyTournaments.RLastGame
import NoisyTournaments.VolumeBound

/-!
# Volume bound from any state (ranking, integer form) — agent P4

For an antisymmetric net state `d` with `r` games left, the ranking DP value is at most the sum of
the `2^r` largest weights `2^(agree σ d + #true ω)` over pairs `(σ, ω)`, `ω : Fin r → Bool`
(`exists_vbset`: some `2^r`-set of pairs carries at least `hDP r d`; `sum_le_vbGreedy`: no
`m`-set carries more than the greedy sum `vbGreedy`). Hence `hDP_R_le_vbGreedy`.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ}

/-- Number of `true` entries of a path. -/
def cntT {r : ℕ} (ω : Fin r → Bool) : ℕ := #(univ.filter fun k => ω k = true)

lemma cntT_cons {r : ℕ} (b : Bool) (ω : Fin r → Bool) :
    cntT (Fin.cons b ω : Fin (r + 1) → Bool) = cntT ω + (if b then 1 else 0) := by
  simp only [cntT, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp [add_comm]

lemma cntT_le {r : ℕ} (ω : Fin r → Bool) : cntT ω ≤ r := by
  unfold cntT
  calc #(univ.filter fun k => ω k = true) ≤ #(univ : Finset (Fin r)) := card_filter_le _ _
    _ = r := by simp

lemma card_cntT : ∀ (r t : ℕ), #(univ.filter fun ω : Fin r → Bool => cntT ω = t) = r.choose t := by
  intro r
  induction r with
  | zero =>
    intro t
    rcases t with _ | t
    · simp [cntT]
    · simp [cntT]
  | succ r ih =>
    intro t
    rw [card_filter_succ]
    simp only [cntT_cons, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [ih t, ← choose_aux r t]
    rcases t with _ | t
    · simp
    · simp only [Nat.add_right_cancel_iff, ih t, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      ring

/-- Weight of an index `(σ, ω)` at state `d`. -/
def vbw (d : Net K) {r : ℕ} (x : Equiv.Perm (Fin K) × (Fin r → Bool)) : ℕ :=
  2 ^ (agree x.1 d + cntT x.2)

/-- Some set of at most `2^r` indices carries at least the ranking DP value. -/
theorem exists_vbset (hK : 2 ≤ K) : ∀ (r : ℕ) (d : Net K), Antisymm d →
    ∃ S : Finset (Equiv.Perm (Fin K) × (Fin r → Bool)), #S ≤ 2 ^ r ∧
      hDP (α := Equiv.Perm (Fin K)) RankCorrect r d ≤ ∑ x ∈ S, vbw d x := by
  intro r
  induction r with
  | zero =>
    intro d _
    obtain ⟨τ, -, hτ⟩ := Finset.exists_mem_eq_sup'
      (univ_nonempty (α := Equiv.Perm (Fin K))) (fun τ => 2 ^ agree τ d)
    refine ⟨{(τ, Fin.elim0)}, by simp, ?_⟩
    simp only [hDP, hLeaf_R_eq, hτ, sum_singleton, vbw]
    simp [cntT]
  | succ r ih =>
    intro d hd
    have hne := pairs_nonempty hK
    obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_eq_sup' hne (fun x : Fin K × Fin K =>
      hGain d x.1 x.2 * hDP (α := Equiv.Perm (Fin K)) RankCorrect r (addNet d x.1 x.2)
        + hGain d x.2 x.1 * hDP (α := Equiv.Perm (Fin K)) RankCorrect r (addNet d x.2 x.1))
    have hij : x.1 ≠ x.2 := mem_pairs.1 hx
    obtain ⟨S1, hS1, h1⟩ := ih _ (antisymm_addNet hd hij)
    obtain ⟨S2, hS2, h2⟩ := ih _ (antisymm_addNet hd hij.symm)
    let f1 : Equiv.Perm (Fin K) × (Fin r → Bool) → Equiv.Perm (Fin K) × (Fin (r + 1) → Bool) :=
      fun y => (y.1, Fin.cons (decide (Better y.1 x.1 x.2)) y.2)
    let f2 : Equiv.Perm (Fin K) × (Fin r → Bool) → Equiv.Perm (Fin K) × (Fin (r + 1) → Bool) :=
      fun y => (y.1, Fin.cons (decide (Better y.1 x.2 x.1)) y.2)
    have inj1 : Function.Injective f1 := by
      intro y z h
      simp only [f1, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      exact Prod.ext e1 (Fin.cons_injective2 e2).2
    have inj2 : Function.Injective f2 := by
      intro y z h
      simp only [f2, Prod.mk.injEq] at h
      obtain ⟨e1, e2⟩ := h
      exact Prod.ext e1 (Fin.cons_injective2 e2).2
    have hdis : Disjoint (S1.map ⟨f1, inj1⟩) (S2.map ⟨f2, inj2⟩) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hz1 hz2
      obtain ⟨y, -, rfl⟩ := hz1
      obtain ⟨y', -, hy'⟩ := hz2
      simp only [f1, f2, Prod.mk.injEq] at hy'
      obtain ⟨e1, e2⟩ := hy'
      have e0 := congrFun e2 0
      simp only [Fin.cons_zero] at e0
      rw [e1] at e0
      rcases better_cases y.1 hij with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
      · simp [hb, hb'] at e0
      · simp [hb, hb'] at e0
    have e1 : ∀ y, vbw d (f1 y) = hGain d x.1 x.2 * vbw (addNet d x.1 x.2) y := by
      intro y
      have hh := hGain_mul_pow_agree hd hij y.1
      simp only [vbw, f1, cntT_cons, pow_add]
      rw [show hGain d x.1 x.2 * (2 ^ agree y.1 (addNet d x.1 x.2) * 2 ^ cntT y.2)
          = (hGain d x.1 x.2 * 2 ^ agree y.1 (addNet d x.1 x.2)) * 2 ^ cntT y.2 by ring, hh]
      by_cases hb : Better y.1 x.1 x.2 <;> simp [hb] <;> ring
    have e2 : ∀ y, vbw d (f2 y) = hGain d x.2 x.1 * vbw (addNet d x.2 x.1) y := by
      intro y
      have hh := hGain_mul_pow_agree hd hij.symm y.1
      simp only [vbw, f2, cntT_cons, pow_add]
      rw [show hGain d x.2 x.1 * (2 ^ agree y.1 (addNet d x.2 x.1) * 2 ^ cntT y.2)
          = (hGain d x.2 x.1 * 2 ^ agree y.1 (addNet d x.2 x.1)) * 2 ^ cntT y.2 by ring, hh]
      by_cases hb : Better y.1 x.2 x.1 <;> simp [hb] <;> ring
    refine ⟨S1.map ⟨f1, inj1⟩ ∪ S2.map ⟨f2, inj2⟩, ?_, ?_⟩
    · calc #(S1.map ⟨f1, inj1⟩ ∪ S2.map ⟨f2, inj2⟩) ≤ #(S1.map ⟨f1, inj1⟩) + #(S2.map ⟨f2, inj2⟩) :=
            card_union_le _ _
        _ = #S1 + #S2 := by rw [card_map, card_map]
        _ ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
    · rw [sum_union hdis, sum_map, sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [sum_congr rfl (fun y _ => e1 y), sum_congr rfl (fun y _ => e2 y), ← mul_sum, ← mul_sum]
      have hD : hDP (α := Equiv.Perm (Fin K)) RankCorrect (r + 1) d
          = hGain d x.1 x.2 * hDP (α := Equiv.Perm (Fin K)) RankCorrect r (addNet d x.1 x.2)
            + hGain d x.2 x.1 * hDP (α := Equiv.Perm (Fin K)) RankCorrect r (addNet d x.2 x.1) := by
        simp only [hDP, hne, dite_true]
        exact hxv
      rw [hD]
      exact add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

lemma agree_le_posPart (σ : Equiv.Perm (Fin K)) (d : Net K) : agree σ d ≤ posPart d := by
  unfold agree posPart
  refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
  split_ifs <;> omega

/-- Level counts: number of indices with exponent `E - j`. -/
def vbLevel (d : Net K) (r E j : ℕ) : ℕ :=
  #(univ.filter fun x : Equiv.Perm (Fin K) × (Fin r → Bool) => E - (agree x.1 d + cntT x.2) = j)

/-- Greedy sum of the `m` largest weights (top exponent `E`). -/
def vbGreedy (d : Net K) (r m E : ℕ) : ℕ :=
  ∑ j ∈ range (E + 1), min (vbLevel d r E j) (m - min m (∑ l ∈ range j, vbLevel d r E l)) * 2 ^ (E - j)

lemma sum_greedy_coef (n : ℕ → ℕ) (m : ℕ) :
    ∀ k, ∑ j ∈ range k, min (n j) (m - min m (∑ l ∈ range j, n l)) = min m (∑ l ∈ range k, n l) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, sum_range_succ]; omega

/-- No set of at most `m` indices carries more than the greedy sum. -/
theorem sum_le_vbGreedy (d : Net K) (r m E : ℕ) (hE : ∀ σ : Equiv.Perm (Fin K), agree σ d + r ≤ E)
    (S : Finset (Equiv.Perm (Fin K) × (Fin r → Bool))) (hS : #S ≤ m) :
    ∑ x ∈ S, vbw d x ≤ vbGreedy d r m E := by
  set g : Equiv.Perm (Fin K) × (Fin r → Bool) → ℕ := fun x => E - (agree x.1 d + cntT x.2) with hg
  have he : ∀ x : Equiv.Perm (Fin K) × (Fin r → Bool), agree x.1 d + cntT x.2 = E - g x := by
    intro x
    have := hE x.1
    have := cntT_le x.2
    simp only [hg]; omega
  have hgr : ∀ x, g x ∈ range (E + 1) := fun x => by simp only [mem_range, hg]; omega
  -- fiberwise decomposition
  have hsum : ∀ T : Finset (Equiv.Perm (Fin K) × (Fin r → Bool)),
      ∑ x ∈ T, vbw d x = ∑ j ∈ range (E + 1), #(T.filter fun x => g x = j) * 2 ^ (E - j) := by
    intro T
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (fun x _ => hgr x)]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine sum_congr rfl (fun x hx => ?_)
    rw [mem_filter] at hx
    simp only [vbw, he x, hx.2]
  have hcnt : ∀ (T : Finset (Equiv.Perm (Fin K) × (Fin r → Bool))) (k : ℕ),
      ∑ j ∈ range k, #(T.filter fun x => g x = j) = #(T.filter fun x => g x < k) := by
    intro T k
    rw [card_eq_sum_card_fiberwise (f := g) (t := range k)
      (fun x hx => by simpa using (mem_filter.1 hx).2)]
    refine sum_congr rfl (fun j hj => ?_)
    congr 1
    ext x
    simp only [mem_filter, mem_range] at hj ⊢
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  rw [hsum S]
  set bj : ℕ → ℕ := fun j => min (vbLevel d r E j) (m - min m (∑ l ∈ range j, vbLevel d r E l))
    with hbj
  show _ ≤ ∑ j ∈ range (E + 1), bj j * 2 ^ (E - j)
  have hlev : ∀ j, vbLevel d r E j = #(univ.filter fun x : Equiv.Perm (Fin K) × (Fin r → Bool) => g x = j) :=
    fun j => rfl
  have hpre : ∀ k, ∑ j ∈ range k, #(S.filter fun x => g x = j) ≤ ∑ j ∈ range k, bj j := by
    intro k
    have h1 := hcnt S k
    have h2 := sum_greedy_coef (vbLevel d r E) m k
    have h3 : ∑ l ∈ range k, vbLevel d r E l = #(univ.filter fun x => g x < k) := by
      simp only [hlev]; exact hcnt univ k
    have h4 : #(S.filter fun x => g x < k) ≤ #(univ.filter fun x => g x < k) :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    have h5 : #(S.filter fun x => g x < k) ≤ m := le_trans (card_filter_le _ _) hS
    simp only [hbj]
    rw [h1, h2, h3]; exact le_min h5 h4
  have key := sum_mul_le_of_prefix (F := ℚ)
    (fun j => ((#(S.filter fun x => g x = j) : ℕ) : ℚ)) (fun j => ((bj j : ℕ) : ℚ))
    (E + 1) (fun j => (2 : ℚ) ^ (E - j))
    (fun k _ => by exact_mod_cast hpre k)
    (fun j _ => by positivity)
    (fun i j hij hj => pow_le_pow_right₀ (by norm_num) (by omega))
  exact_mod_cast key

/-- **Volume bound from any state** (ranking, integer form). -/
theorem hDP_R_le_vbGreedy (hK : 2 ≤ K) (r : ℕ) (d : Net K) (hd : Antisymm d) (E : ℕ)
    (hE : ∀ σ : Equiv.Perm (Fin K), agree σ d + r ≤ E) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r d ≤ vbGreedy d r (2 ^ r) E := by
  obtain ⟨S, hS, h⟩ := exists_vbset hK r d hd
  exact le_trans h (sum_le_vbGreedy d r (2 ^ r) E hE S hS)

/-- Level counts through binomial coefficients. -/
lemma vbLevel_eq (d : Net K) (r E j : ℕ) (hj : j ≤ E) (hE : ∀ σ : Equiv.Perm (Fin K), agree σ d + r ≤ E) :
    vbLevel d r E j = ∑ σ : Equiv.Perm (Fin K),
      (if agree σ d ≤ E - j then r.choose (E - j - agree σ d) else 0) := by
  unfold vbLevel
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [← card_filter]
  have ha := hE σ
  split_ifs with h
  · rw [← card_cntT r (E - j - agree σ d)]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    have := cntT_le ω
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _
    have := cntT_le ω
    dsimp only
    omega

end NoisyTournament
