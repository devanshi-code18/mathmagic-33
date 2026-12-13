import Q2.Pendant
import MM33P3.Poset.OsumCard
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Counting: `e(Y_k + A_m) · k! · 2^k = (2k + m)!`, so `e(Y_k) = (2k−1)!!`, and the loss recursion

* `card_Ext_pend_univ`: after the `k` pairs, `e = (2k + m)! / 2^k` (each free pair halves `e`).
* `card_Ext_pend_univ_eq`: `e(pairs) = k! · e(Y_k + A_m)` (the winners' order splits the
  extensions into `k!` relabelled copies of `Y_k + A_m`).
* `card_Ext_Ypend`: `2^k · k! · e(Y_k + A_m) = (2k + m)!`; `card_Ext_Ypend_zero`: `e(Y_k) = (2k−1)!!`.
* `delta_pairs_le`: with `δ(K) = log₂ K! − g(K)` and `λ = loss`,
  `δ(2k + m) ≤ δ(k) + λ(Y_k + A_m)`.
-/

namespace NoisyTournament.Q2

open Finset NoisyTournament.LB NoisyTournament.P3

section Count

variable {n : ℕ}

theorem card_Ext_split (r : Fin n → Fin n → Prop) {x y : Fin n} (hxy : x ≠ y) :
    (Ext r).card = (Ext (addEdge r x y)).card + (Ext (addEdge r y x)).card := by
  classical
  rw [Ext_addEdge, Ext_addEdge]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [mem_union, mem_filter]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (σ.injective.ne hxy) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2

theorem card_filter_mul (E : Finset (Equiv.Perm (Fin n))) (π : Equiv.Perm (Fin n)) :
    (univ.filter fun τ => τ * π ∈ E).card = E.card := by
  classical
  refine Finset.card_bij' (fun τ _ => τ * π) (fun σ _ => σ * π⁻¹) ?_ ?_ ?_ ?_
  · intro τ hτ
    simpa using hτ
  · intro σ hσ
    simpa using hσ
  · intro τ _
    simp
  · intro σ _
    simp

/-- Comparing a pair swapped by an automorphism splits `e` into two equal halves. -/
theorem card_Ext_swap {r : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, r (π i) (π j) ↔ r i j) {a b : Fin n} (ha : π a = b) (hb : π b = a) :
    (Ext (addEdge r b a)).card = (Ext (addEdge r a b)).card := by
  rw [← Ext_addEdge_swap π hπ ha hb, card_filter_mul]

end Count

section PairsCount

variable {k : ℕ}

theorem card_Ext_pend (m : ℕ) : ∀ (n : ℕ) (J : Finset (Fin k)), (univ \ J).card = n →
    (Ext (pend m J)).card = 2 ^ n * (Ext (pend m (univ : Finset (Fin k)))).card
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
      have ih := card_Ext_pend m n (insert i J) hcard
      have hsplit := card_Ext_split (pend m J) (xx_ne_yy m i i)
      have hsw := card_Ext_swap (Equiv.swap (xx m i) (yy m i)) (pend_aut hiJ)
        (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
      rw [hsw, pend_insert, ih] at hsplit
      rw [hsplit, pow_succ]
      ring

/-- After the `k` free pairs: `2^k · e = (2k + m)!`. -/
theorem card_Ext_pend_univ (m : ℕ) :
    2 ^ k * (Ext (pend m (univ : Finset (Fin k)))).card = (k + k + m).factorial := by
  have h := card_Ext_pend (k := k) m k ∅ (by simp)
  rw [pend_empty, Ext_empty_rel, card_univ, Fintype.card_perm, Fintype.card_fin] at h
  exact h.symm

/-- The relative order of the winners determines the order `τ` of `Fin k`. -/
theorem perm_eq_of_agree {τ τ' : Equiv.Perm (Fin k)} (h : ∀ i j, τ i < τ j ↔ τ' i < τ' j) :
    τ = τ' := by
  have hm : StrictMono (τ' * τ⁻¹ : Equiv.Perm (Fin k)) := by
    intro a b hab
    have := (h (τ⁻¹ a) (τ⁻¹ b)).1 (by simpa using hab)
    simpa using this
  have hid := hm.eq_id
  ext i
  have := congrFun hid (τ i)
  simp at this
  rw [this]

/-- Every order of the winners is the order of some `τ`. -/
theorem exists_agree (σ : Equiv.Perm (Fin (k + k + m))) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i j, σ (yy m i) < σ (yy m j) ↔ τ i < τ j := by
  set f : Fin k → Fin (k + k + m) := fun i => σ (yy m i) with hf
  have hinj : Function.Injective f := by
    intro i j hij
    exact yy_inj.1 (σ.injective hij)
  have hsm : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hinj.comp (Tuple.sort f).injective)
  refine ⟨(Tuple.sort f)⁻¹, fun i j => ?_⟩
  have := hsm.lt_iff_lt (a := (Tuple.sort f)⁻¹ i) (b := (Tuple.sort f)⁻¹ j)
  simpa [Function.comp_apply, hf] using this

/-- The winners' order splits the extensions into `k!` relabelled copies of `Y_k + A_m`. -/
theorem card_Ext_pend_univ_eq (m : ℕ) :
    (Ext (pend m (univ : Finset (Fin k)))).card = k.factorial * (Ext (Ypend k m)).card := by
  classical
  have hcover : Ext (pend m (univ : Finset (Fin k))) =
      (univ : Finset (Equiv.Perm (Fin k))).biUnion fun τ => Ext (Ytau m τ) := by
    ext σ
    rw [mem_biUnion]
    constructor
    · intro hσ
      obtain ⟨τ, hτ⟩ := exists_agree (m := m) σ
      refine ⟨τ, mem_univ _, ?_⟩
      rw [← liftSet_single, mem_liftSet]
      exact ⟨hσ, τ, mem_singleton_self _, hτ⟩
    · rintro ⟨τ, -, hσ⟩
      rw [← liftSet_single, mem_liftSet] at hσ
      exact hσ.1
  rw [hcover, card_biUnion]
  · have : ∀ τ ∈ (univ : Finset (Equiv.Perm (Fin k))),
        (Ext (Ytau m τ)).card = (Ext (Ypend k m)).card := by
      intro τ _
      rw [Ext_Ytau, card_filter_mul]
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  · intro τ _ τ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    rw [← liftSet_single, mem_liftSet] at h1 h2
    obtain ⟨-, τ1, h1s, h1a⟩ := h1
    obtain ⟨-, τ2, h2s, h2a⟩ := h2
    rw [mem_singleton] at h1s h2s
    subst h1s; subst h2s
    exact hne (perm_eq_of_agree fun i j => (h1a i j).symm.trans (h2a i j))

/-- **Counting.** `2^k · k! · e(Y_k + A_m) = (2k + m)!`. -/
theorem card_Ext_Ypend (k m : ℕ) :
    2 ^ k * k.factorial * (Ext (Ypend k m)).card = (k + k + m).factorial := by
  rw [mul_assoc, ← card_Ext_pend_univ_eq, card_Ext_pend_univ]

/-- `e(Y_k) = (2k − 1)!!`. -/
theorem card_Ext_Ypend_zero (k : ℕ) : (Ext (Ypend k 0)).card = Nat.doubleFactorial (2 * k - 1) := by
  have h := card_Ext_Ypend k 0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Ypend] at h ⊢
    exact h
  · have hf : (k + k + 0).factorial = 2 ^ k * k.factorial * Nat.doubleFactorial (2 * k - 1) := by
      have e1 : k + k + 0 = (2 * k - 1) + 1 := by omega
      rw [e1, Nat.factorial_eq_mul_doubleFactorial]
      have e2 : 2 * k - 1 + 1 = 2 * k := by omega
      rw [e2, Nat.doubleFactorial_two_mul]
    rw [hf] at h
    have hpos : 0 < 2 ^ k * k.factorial := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos h

/-- **Loss recursion.** `δ(2k + m) ≤ δ(k) + λ(Y_k + A_m)` with `δ(K) = log₂ K! − g(K)`. -/
theorem delta_pairs_le (k m : ℕ) :
    Real.logb 2 ((k + k + m).factorial : ℝ) - gNR (k + k + m) ≤
      (Real.logb 2 (k.factorial : ℝ) - gNR k) + loss (Ypend k m) := by
  have hc := card_Ext_Ypend k m
  have hg := gNR_pairs_ge k m
  have hY : (0 : ℝ) < ((Ext (Ypend k m)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (Ypend_nonempty k m)
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.logb 2 ((k + k + m).factorial : ℝ) =
      k + Real.logb 2 (k.factorial : ℝ) + Real.logb 2 ((Ext (Ypend k m)).card : ℝ) := by
    rw [← hc]
    push_cast
    rw [Real.logb_mul (by positivity) hY.ne', Real.logb_mul h2.ne' hk.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    ring
  have hg' : (k : ℝ) + (gNR k : ℝ) + (fR (Ypend k m) : ℝ) ≤ (gNR (k + k + m) : ℝ) := by
    exact_mod_cast hg
  rw [hlog, loss]
  linarith

end PairsCount

end NoisyTournament.Q2

namespace NoisyTournament.Q2

open Finset NoisyTournament.LB NoisyTournament.P3

/-- **Conditional logarithmic bound.** If the insertion stages `Y_k` and `Y_k + A_1` all have loss
at most `C`, then `δ(K) = log₂ K! − g(K) ≤ C · ⌊log₂ K⌋` for every `K ≥ 1`. -/
theorem delta_le_log_of_loss_le (C : ℝ)
    (hC : ∀ k : ℕ, loss (Ypend k 0) ≤ C ∧ loss (Ypend k 1) ≤ C) :
    ∀ K : ℕ, 1 ≤ K → Real.logb 2 (K.factorial : ℝ) - gNR K ≤ C * (Nat.log 2 K : ℝ) := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK
    rcases Nat.lt_or_ge K 2 with hlt | hge
    · have : K = 1 := by omega
      subst this
      simp
    · obtain ⟨k, m, hm, rfl⟩ : ∃ k m, m < 2 ∧ K = k + k + m := ⟨K / 2, K % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hrec := delta_pairs_le k m
      have hih := ih k (by omega) hk1
      have hloss : loss (Ypend k m) ≤ C := by
        interval_cases m
        · exact (hC k).1
        · exact (hC k).2
      have hlog : Nat.log 2 (k + k + m) = Nat.log 2 k + 1 := by
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), show (k + k + m) / 2 = k by omega]
      rw [hlog]
      push_cast
      nlinarith
