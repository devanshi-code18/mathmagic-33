import NoisyTournaments.Defs

namespace NoisyTournament

open Finset

section Greedy

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Prefix domination against a nonnegative antitone weight (Abel summation). -/
theorem sum_mul_le_of_prefix (a b : ℕ → F) :
    ∀ (n : ℕ) (f : ℕ → F), (∀ k ≤ n, ∑ j ∈ range k, a j ≤ ∑ j ∈ range k, b j) →
      (∀ j < n, 0 ≤ f j) → (∀ i j, i ≤ j → j < n → f j ≤ f i) →
      ∑ j ∈ range n, a j * f j ≤ ∑ j ∈ range n, b j * f j := by
  intro n
  induction n with
  | zero => intro f _ _ _; simp
  | succ n ih =>
    intro f hpre hnn hanti
    have key : ∀ c : ℕ → F, ∑ j ∈ range (n + 1), c j * f j =
        ∑ j ∈ range n, c j * (f j - f n) + f n * ∑ j ∈ range (n + 1), c j := by
      intro c
      have h1 : ∑ j ∈ range n, c j * (f j - f n) =
          ∑ j ∈ range n, c j * f j - (∑ j ∈ range n, c j) * f n := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [key a, key b]
    have hfn : 0 ≤ f n := hnn n (Nat.lt_succ_self n)
    have h2 := ih (fun j => f j - f n) (fun k hk => hpre k (Nat.le_succ_of_le hk))
      (fun j hj => sub_nonneg.mpr (hanti j n hj.le (Nat.lt_succ_self n)))
      (fun i j hij hj => sub_le_sub_right (hanti i j hij (Nat.lt_succ_of_lt hj)) _)
    have h3 : f n * ∑ j ∈ range (n + 1), a j ≤ f n * ∑ j ∈ range (n + 1), b j :=
      mul_le_mul_of_nonneg_left (hpre (n + 1) le_rfl) hfn
    exact add_le_add h2 h3

end Greedy

/-- Greedy coefficient: how many copies of level `j` the top-`m` selection takes. -/
def gcoef (c N m j : ℕ) : ℕ :=
  min (c * N.choose j) (m - min m (c * ∑ i ∈ Finset.range j, N.choose i))

theorem sum_gcoef (c N m : ℕ) :
    ∀ k, ∑ j ∈ range k, gcoef c N m j = min m (c * ∑ i ∈ range k, N.choose i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add, gcoef]
    omega


section Paths

variable {K : ℕ} {α : Type}

theorem better_cases (σ : Equiv.Perm (Fin K)) {i j : Fin K} (h : i ≠ j) :
    (Better σ i j ∧ ¬ Better σ j i) ∨ (¬ Better σ i j ∧ Better σ j i) := by
  unfold Better
  have hne : σ i ≠ σ j := σ.injective.ne h
  rcases lt_trichotomy (σ i) (σ j) with h1 | h1 | h1
  · exact Or.inl ⟨h1, not_lt.mpr h1.le⟩
  · exact absurd h1 hne
  · exact Or.inr ⟨not_lt.mpr h1.le, h1⟩

theorem upsets_le (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool), t.upsets σ ω ≤ n
  | _, .leaf _, _ => by simp [Strategy.upsets]
  | _, .game i j h a b, ω => by
    have ha := upsets_le σ a (Fin.tail ω)
    have hb := upsets_le σ b (Fin.tail ω)
    simp only [Strategy.upsets]
    split_ifs <;> omega

theorem pow_aux_win {F : Type*} [Field F] (p : F) {m u : ℕ} (h : u ≤ m) :
    p * (p ^ (m - u) * (1 - p) ^ u) = p ^ (m + 1 - u) * (1 - p) ^ u := by
  rw [show m + 1 - u = m - u + 1 by omega, pow_succ]; ring

theorem pow_aux_lose {F : Type*} [Field F] (p : F) {m u : ℕ} (h : u ≤ m) :
    (1 - p) * (p ^ (m - u) * (1 - p) ^ u) = p ^ (m + 1 - (1 + u)) * (1 - p) ^ (1 + u) := by
  rw [show m + 1 - (1 + u) = m - u by omega, pow_add, pow_one]; ring

theorem pathProb_eq {F : Type*} [Field F] (p : F) (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool),
      pathProb p σ t ω = p ^ (n - t.upsets σ ω) * (1 - p) ^ (t.upsets σ ω)
  | _, .leaf _, _ => by simp [pathProb, Strategy.upsets]
  | _, .game i j h a b, ω => by
    have ha := upsets_le σ a (Fin.tail ω)
    have hb := upsets_le σ b (Fin.tail ω)
    simp only [pathProb, Strategy.upsets, winProb]
    rw [pathProb_eq p σ a, pathProb_eq p σ b]
    rcases better_cases σ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases hω : ω 0 <;> simp [h1, h2]
    all_goals first
      | exact pow_aux_win p ha | exact pow_aux_win p hb
      | exact pow_aux_lose p ha | exact pow_aux_lose p hb


theorem card_filter_succ {n : ℕ} (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    #(univ.filter P) = #(univ.filter fun ω' : Fin n → Bool => P (Fin.cons true ω'))
      + #(univ.filter fun ω' : Fin n → Bool => P (Fin.cons false ω')) := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]
  rfl

theorem choose_aux (n j : ℕ) :
    n.choose j + (if j = 0 then 0 else n.choose (j - 1)) = (n + 1).choose j := by
  rcases j with _ | j
  · simp
  · simp [Nat.choose_succ_succ, add_comm]

theorem card_one_add (σ : Equiv.Perm (Fin K)) {n : ℕ} (s : Strategy K α n)
    (hs : ∀ x, #(univ.filter fun ω => s.upsets σ ω = x) = n.choose x) (x : ℕ) :
    #(univ.filter fun ω => 1 + s.upsets σ ω = x) = if x = 0 then 0 else n.choose (x - 1) := by
  rcases x with _ | x
  · simp
  · rw [Finset.filter_congr (q := fun ω => s.upsets σ ω = x) (fun ω _ => by omega)]
    simp [hs]

/-- Exactly `C(n, j)` outcome paths carry `j` upsets. -/
theorem card_upsets_eq (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (j : ℕ),
      #(univ.filter fun ω => t.upsets σ ω = j) = n.choose j
  | _, .leaf _, j => by
    rcases j with _ | j <;> simp [Strategy.upsets]
  | _, .game i₀ j₀ h a b, j => by
    have ha := card_upsets_eq σ a
    have hb := card_upsets_eq σ b
    rw [card_filter_succ]
    simp only [Strategy.upsets, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.false_eq_true]
    rcases better_cases σ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, ↓reduceIte, zero_add]
    · rw [ha j, card_one_add σ b hb j, choose_aux]
    · rw [card_one_add σ a ha j, hb j, add_comm, choose_aux]

theorem sum_pathProb_eq {F : Type*} [Field F] (p : F) (σ : Equiv.Perm (Fin K)) {N : ℕ}
    (t : Strategy K α N) (S : Finset (Fin N → Bool)) :
    ∑ ω ∈ S, pathProb p σ t ω = ∑ j ∈ range (N + 1),
      (#(S.filter fun ω => t.upsets σ ω = j) : F) * (p ^ (N - j) * (1 - p) ^ j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range (N + 1))
    (g := fun ω => t.upsets σ ω)
    (fun ω _ => mem_range.mpr (Nat.lt_succ_of_le (upsets_le σ t ω)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  calc ∑ ω ∈ S with t.upsets σ ω = j, pathProb p σ t ω
      = ∑ ω ∈ S with t.upsets σ ω = j, p ^ (N - j) * (1 - p) ^ j :=
        Finset.sum_congr rfl (fun ω hω => by rw [pathProb_eq, (mem_filter.mp hω).2])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem sum_card_level (σ : Equiv.Perm (Fin K)) {N : ℕ} (t : Strategy K α N)
    (S : Finset (Fin N → Bool)) (k : ℕ) :
    ∑ j ∈ range k, #(S.filter fun ω => t.upsets σ ω = j) =
      #(S.filter fun ω => t.upsets σ ω < k) := by
  rw [card_eq_sum_card_fiberwise (f := fun ω => t.upsets σ ω) (t := range k)
    (fun ω hω => mem_range.mpr (mem_filter.mp (Finset.mem_coe.mp hω)).2)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.filter_filter]
  have hj' := mem_range.mp hj
  congr 1
  exact Finset.filter_congr (fun ω _ => by dsimp only; omega)

theorem card_upsets_lt (σ : Equiv.Perm (Fin K)) {N : ℕ} (t : Strategy K α N) (k : ℕ) :
    #(univ.filter fun ω => t.upsets σ ω < k) = ∑ j ∈ range k, N.choose j := by
  rw [← sum_card_level]
  exact Finset.sum_congr rfl (fun j _ => card_upsets_eq σ t j)

end Paths

section TopSum

variable {F : Type*} [Field F]

/-- Sum of the m largest entries of the multiset {p^(N-j) (1-p)^j with multiplicity c * C(N,j),
j = 0..N} (greedy formula). -/
def topSum (p : F) (c N m : ℕ) : F :=
  ∑ j ∈ Finset.range (N + 1),
    ((min (c * N.choose j) (m - min m (c * ∑ i ∈ Finset.range j, N.choose i)) : ℕ) : F) *
      p ^ (N - j) * (1 - p) ^ j

theorem topSum_eq (p : F) (c N m : ℕ) :
    topSum p c N m = ∑ j ∈ range (N + 1), (gcoef c N m j : F) * (p ^ (N - j) * (1 - p) ^ j) := by
  unfold topSum gcoef
  exact Finset.sum_congr rfl (fun j _ => by ring)

end TopSum

section Bound

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem wt_succ_le {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N j : ℕ} (hj : j + 1 ≤ N) :
    p ^ (N - (j + 1)) * (1 - p) ^ (j + 1) ≤ p ^ (N - j) * (1 - p) ^ j := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp2
  have hqp : 1 - p ≤ p := by linarith
  have hA : 0 ≤ p ^ (N - (j + 1)) * (1 - p) ^ j := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  rw [show N - j = N - (j + 1) + 1 by omega, pow_succ, pow_succ]
  calc p ^ (N - (j + 1)) * ((1 - p) ^ j * (1 - p))
      = (p ^ (N - (j + 1)) * (1 - p) ^ j) * (1 - p) := by ring
    _ ≤ (p ^ (N - (j + 1)) * (1 - p) ^ j) * p := mul_le_mul_of_nonneg_left hqp hA
    _ = p ^ (N - (j + 1)) * p * (1 - p) ^ j := by ring

theorem wt_anti {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    p ^ (N - j) * (1 - p) ^ j ≤ p ^ (N - i) * (1 - p) ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    exact le_trans (wt_succ_le hp1 hp2 (by omega)) (ih (by omega) (by omega))

variable {K : ℕ} {α : Type}

/-- Volume bound for any family of path sets whose truncated level counts are dominated. -/
theorem vb_general {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N : ℕ} (t : Strategy K α N)
    (S : Equiv.Perm (Fin K) → Finset (Fin N → Bool)) (c m d : ℕ)
    (h : ∀ k, ∑ σ, #((S σ).filter fun ω => t.upsets σ ω < k) ≤
      d * min m (c * ∑ i ∈ range k, N.choose i)) :
    ∑ σ, ∑ ω ∈ S σ, pathProb p σ t ω ≤ (d : F) * topSum p c N m := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp1
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp2
  rw [Finset.sum_congr rfl (fun σ _ => sum_pathProb_eq p σ t (S σ)), Finset.sum_comm,
    topSum_eq, Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  have hb : ∀ j, (d : F) * ((gcoef c N m j : F) * (p ^ (N - j) * (1 - p) ^ j)) =
      ((d * gcoef c N m j : ℕ) : F) * (p ^ (N - j) * (1 - p) ^ j) := by
    intro j; push_cast; ring
  simp_rw [hb]
  apply sum_mul_le_of_prefix
  · intro k _
    have hN : ∑ j ∈ range k, ∑ σ, #((S σ).filter fun ω => t.upsets σ ω = j) ≤
        ∑ j ∈ range k, d * gcoef c N m j := by
      rw [Finset.sum_comm, ← Finset.mul_sum, sum_gcoef]
      rw [Finset.sum_congr rfl (fun σ _ => sum_card_level σ t (S σ) k)]
      exact h k
    exact_mod_cast hN
  · intro j _
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _)
  · intro i j hij hj
    exact wt_anti hp1 hp2 hij (Nat.lt_succ_iff.mp hj)

theorem card_paths (N : ℕ) : #(univ : Finset (Fin N → Bool)) = 2 ^ N := by
  simp

/-- Volume bound, ranking. -/
theorem vb_R {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) {N : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t ≤ ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) := by
  unfold successR success
  rw [Finset.sum_congr rfl (fun σ _ => (Finset.sum_filter _ _).symm)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have key := vb_general hp1 hp2 t
    (fun σ => univ.filter fun ω => RankCorrect (t.leafGuess ω) σ) K.factorial (2 ^ N) 1 ?_
  · simpa using key
  intro k
  rw [one_mul]
  apply le_min
  · calc ∑ σ, #((univ.filter fun ω => RankCorrect (t.leafGuess ω) σ).filter
            fun ω => t.upsets σ ω < k)
        ≤ ∑ σ, #(univ.filter fun ω => t.leafGuess ω = σ) :=
          Finset.sum_le_sum (fun σ _ => Finset.card_le_card (Finset.filter_subset _ _))
      _ = #(univ : Finset (Fin N → Bool)) :=
          (card_eq_sum_card_fiberwise (fun ω _ => mem_univ (t.leafGuess ω))).symm
      _ = 2 ^ N := card_paths N
  · calc ∑ σ, #((univ.filter fun ω => RankCorrect (t.leafGuess ω) σ).filter
            fun ω => t.upsets σ ω < k)
        ≤ ∑ σ : Equiv.Perm (Fin K), #(univ.filter fun ω => t.upsets σ ω < k) :=
          Finset.sum_le_sum (fun σ _ => Finset.card_le_card
            (Finset.monotone_filter_left _ (Finset.filter_subset _ _)))
      _ = ∑ σ : Equiv.Perm (Fin K), ∑ j ∈ range k, N.choose j :=
          Finset.sum_congr rfl (fun σ _ => card_upsets_lt σ t k)
      _ = K.factorial * ∑ j ∈ range k, N.choose j := by
          simp [Finset.sum_const, Fintype.card_perm]

theorem card_perm_apply_eq (hK : 0 < K) (x z : Fin K) :
    #(univ.filter fun σ : Equiv.Perm (Fin K) => σ x = z) = (K - 1).factorial := by
  have heq : ∀ z', #(univ.filter fun σ : Equiv.Perm (Fin K) => σ x = z') =
      #(univ.filter fun σ : Equiv.Perm (Fin K) => σ x = z) := by
    intro z'
    apply Finset.card_bij' (fun σ _ => Equiv.swap z' z * σ) (fun σ _ => Equiv.swap z' z * σ)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.coe_mul, hσ]
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.coe_mul, hσ]
    · intro σ _
      simp [← mul_assoc]
    · intro σ _
      simp [← mul_assoc]
  have htot : #(univ : Finset (Equiv.Perm (Fin K))) =
      ∑ z', #(univ.filter fun σ : Equiv.Perm (Fin K) => σ x = z') :=
    card_eq_sum_card_fiberwise (fun σ _ => mem_univ (σ x))
  rw [Finset.sum_congr rfl (fun z' _ => heq z'), sum_const, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_factorial_pred hK.ne'] at htot
  exact (Nat.eq_of_mul_eq_mul_left hK htot).symm

/-- Volume bound, winner. -/
theorem vb_W {p : F} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1) (hK : 1 ≤ K) {N : ℕ}
    (t : Strategy K (Fin K) N) :
    successW p t ≤
      ((K.factorial : ℕ) : F)⁻¹ * ((K - 1).factorial : F) * topSum p K N (2 ^ N) := by
  unfold successW success
  rw [Finset.sum_congr rfl (fun σ _ => (Finset.sum_filter _ _).symm), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine vb_general hp1 hp2 t
    (fun σ => univ.filter fun ω => WinnerCorrect (t.leafGuess ω) σ) K (2 ^ N)
    (K - 1).factorial ?_
  intro k
  set z : Fin K := ⟨0, hK⟩
  set B := ∑ i ∈ range k, N.choose i
  set n : Fin K → ℕ := fun x => #(univ.filter fun ω => t.leafGuess ω = x)
  have step1 : ∀ σ : Equiv.Perm (Fin K),
      #((univ.filter fun ω => WinnerCorrect (t.leafGuess ω) σ).filter
        fun ω => t.upsets σ ω < k) ≤ min (n (σ.symm z)) B := by
    intro σ
    apply le_min
    · apply Finset.card_le_card
      intro ω hω
      have h1 : WinnerCorrect (t.leafGuess ω) σ := (mem_filter.mp (mem_filter.mp hω).1).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Equiv.eq_symm_apply]
      exact Fin.ext h1
    · exact le_of_le_of_eq
        (Finset.card_le_card (Finset.monotone_filter_left _ (Finset.filter_subset _ _)))
        (card_upsets_lt σ t k)
  calc ∑ σ, #((univ.filter fun ω => WinnerCorrect (t.leafGuess ω) σ).filter
          fun ω => t.upsets σ ω < k)
      ≤ ∑ σ : Equiv.Perm (Fin K), min (n (σ.symm z)) B := Finset.sum_le_sum (fun σ _ => step1 σ)
    _ = ∑ x, ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin K) => σ.symm z = x), min (n x) B :=
        (Finset.sum_fiberwise' univ (fun σ : Equiv.Perm (Fin K) => σ.symm z)
          (fun x => min (n x) B)).symm
    _ = ∑ x, (K - 1).factorial * min (n x) B := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [sum_const, smul_eq_mul, ← card_perm_apply_eq hK x z]
        congr 2
        exact Finset.filter_congr (fun σ _ => by rw [Equiv.symm_apply_eq, eq_comm])
    _ = (K - 1).factorial * ∑ x, min (n x) B := (Finset.mul_sum _ _ _).symm
    _ ≤ (K - 1).factorial * min (2 ^ N) (K * B) := by
        apply Nat.mul_le_mul_left
        apply le_min
        · calc ∑ x, min (n x) B ≤ ∑ x, n x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
            _ = #(univ : Finset (Fin N → Bool)) :=
                (card_eq_sum_card_fiberwise (fun ω _ => mem_univ (t.leafGuess ω))).symm
            _ = 2 ^ N := card_paths N
        · calc ∑ x, min (n x) B ≤ ∑ _x : Fin K, B := Finset.sum_le_sum (fun x _ => min_le_right _ _)
            _ = K * B := by simp

end Bound

section Sanity

/-- `p = 2/3`, `K = 3` (`c = 3! = 6`), `N = 2`, `m = 4`: the four largest entries are four
copies of `(2/3)^2 = 4/9`, total `16/9`. -/
theorem topSum_sanity : topSum (2 / 3 : ℚ) 6 2 4 = 16 / 9 := by
  norm_num [topSum, Finset.sum_range_succ]

/-- Winner case, `c = K = 3`, `N = 2`, `m = 4`: `3 * 4/9 + 2/9 = 14/9`. -/
theorem topSum_sanity_W : topSum (2 / 3 : ℚ) 3 2 4 = 14 / 9 := by
  norm_num [topSum, Finset.sum_range_succ]

#eval topSum (2 / 3 : ℚ) 6 2 4                        -- 16/9
#eval (1 / 6 : ℚ) * topSum (2 / 3 : ℚ) 6 2 4          -- ranking bound K = 3, N = 2
#eval (1 / 6 : ℚ) * topSum (2 / 3 : ℚ) 6 3 8          -- ranking bound K = 3, N = 3
#eval (1 / 3 : ℚ) * topSum (2 / 3 : ℚ) 3 2 4          -- winner bound K = 3, N = 2
#eval (1 / 4 : ℚ) * topSum (2 / 3 : ℚ) 4 3 8          -- winner bound K = 4, N = 3

end Sanity

end NoisyTournament
