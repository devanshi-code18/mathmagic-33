import MM33LB.Basic

/-!
# The universal ranking bound `P_R ≤ (2p)^N / K!` and its equality range `N ≤ g(K)`

`canReach E n` (for a set `E` of orders, the orders consistent with the results so far):
some strategy of `n` further games exists in which every game is non-redundant, i.e. both of
its results are consistent with at least one order (both children keep a nonempty consistent
set). `canReach E 0` says `E` is nonempty. `gNR K` is the largest `n` with
`canReach univ n` = max over non-redundant comparison strategies of the minimum depth at which
the order becomes total (a node admits a non-redundant game iff its consistent set has at least
two orders, `canReach_one_of_two_le_card`).
-/

namespace NoisyTournament
namespace LB

open Finset

variable {K : ℕ}

/-- `canReach E n`: from consistent set `E`, a non-redundant strategy of `n` more games. -/
def canReach : Finset (Equiv.Perm (Fin K)) → ℕ → Prop
  | E, 0 => E.Nonempty
  | E, n + 1 => ∃ i j : Fin K, canReach (E.filter fun σ => σ i < σ j) n ∧
      canReach (E.filter fun σ => σ j < σ i) n

theorem canReach_nonempty : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → E.Nonempty
  | 0, _, h => h
  | _ + 1, _, ⟨_, _, h, _⟩ => (canReach_nonempty h).mono (filter_subset _ _)

theorem canReach_of_succ : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E (n + 1) → canReach E n
  | 0, _, ⟨_, _, h, _⟩ => (canReach_nonempty h).mono (filter_subset _ _)
  | _ + 1, _, ⟨i, j, h1, h2⟩ => ⟨i, j, canReach_of_succ h1, canReach_of_succ h2⟩

theorem canReach_mono {E : Finset (Equiv.Perm (Fin K))} {m n : ℕ} (hmn : m ≤ n)
    (h : canReach E n) : canReach E m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (by omega) (canReach_of_succ (by simpa [Nat.add_assoc] using h))

/-- Volume bound: a non-redundant strategy of depth `n` needs `2^n` consistent orders. -/
theorem two_pow_le_card_of_canReach : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → 2 ^ n ≤ E.card
  | 0, _, h => by simpa using h.card_pos
  | n + 1, E, ⟨i, j, h1, h2⟩ => by
      have c1 := two_pow_le_card_of_canReach h1
      have c2 := two_pow_le_card_of_canReach h2
      have hsub : (E.filter fun σ => σ j < σ i) ⊆ E.filter fun σ => ¬ σ i < σ j := by
        intro σ hσ
        simp only [mem_filter] at hσ ⊢
        exact ⟨hσ.1, not_lt.2 hσ.2.le⟩
      have := Finset.card_le_card hsub
      have := Finset.card_filter_add_card_filter_not (s := E) (fun σ => σ i < σ j)
      rw [pow_succ]
      omega

/-- Two distinct orders disagree on some pair. -/
theorem exists_inverted_pair {σ τ : Equiv.Perm (Fin K)} (h : σ ≠ τ) :
    ∃ i j : Fin K, σ i < σ j ∧ τ j < τ i := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  apply h
  set f : Equiv.Perm (Fin K) := τ * σ.symm with hf
  have fapp : ∀ x, f x = τ (σ.symm x) := fun x => rfl
  have hmono : StrictMono f := by
    intro x y hxy
    have h1 := hne (σ.symm x) (σ.symm y) (by simpa using hxy)
    rw [fapp, fapp]
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : σ.symm x = σ.symm y := τ.injective h1
      have : x = y := σ.symm.injective this
      exact absurd hxy (by rw [this]; exact lt_irrefl _)
  have hinv : StrictMono f.symm := by
    intro x y hxy
    by_contra hc
    have := hmono.monotone (not_lt.1 hc)
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hxy (not_lt.2 this)
  have hid : ∀ x, f x = x := by
    intro x
    have a1 : x ≤ f x := hmono.le_apply
    have a2 : f x ≤ f (f.symm x) := hmono.monotone hinv.le_apply
    simp only [Equiv.apply_symm_apply] at a2
    exact le_antisymm a2 a1
  ext x
  have := hid (σ x)
  rw [fapp, Equiv.symm_apply_apply] at this
  rw [this]

/-- A consistent set with at least two orders admits a non-redundant game. -/
theorem canReach_one_of_two_le_card {E : Finset (Equiv.Perm (Fin K))} (h : 2 ≤ E.card) :
    canReach E 1 := by
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.1 h
  obtain ⟨i, j, h1, h2⟩ := exists_inverted_pair hne
  exact ⟨i, j, ⟨σ, by simp [hσ, h1]⟩, ⟨τ, by simp [hτ, h2]⟩⟩

theorem canReach_zero_iff {E : Finset (Equiv.Perm (Fin K))} : canReach E 0 ↔ E.Nonempty :=
  Iff.rfl

theorem canReach_one_iff {E : Finset (Equiv.Perm (Fin K))} : canReach E 1 ↔ 2 ≤ E.card := by
  constructor
  · intro h
    have := two_pow_le_card_of_canReach h
    simpa using this
  · exact canReach_one_of_two_le_card

/-- Invariance under relabelling the players. -/
theorem canReach_relabel (π : Equiv.Perm (Fin K)) : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → canReach (univ.filter fun τ => τ * π ∈ E) n
  | 0, E, ⟨σ, hσ⟩ => ⟨σ * π⁻¹, by simp [hσ]⟩
  | n + 1, E, ⟨i, j, h1, h2⟩ => by
      refine ⟨π i, π j, ?_, ?_⟩
      · have e : ((univ.filter fun τ => τ * π ∈ E).filter fun τ => τ (π i) < τ (π j)) =
            univ.filter fun τ => τ * π ∈ E.filter (fun σ => σ i < σ j) := by
          ext τ; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [e]; exact canReach_relabel π h1
      · have e : ((univ.filter fun τ => τ * π ∈ E).filter fun τ => τ (π j) < τ (π i)) =
            univ.filter fun τ => τ * π ∈ E.filter (fun σ => σ j < σ i) := by
          ext τ; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [e]; exact canReach_relabel π h2

open Classical in
/-- `g(K)`: the largest depth reachable by a non-redundant comparison strategy from the
empty-information state (`2^g ≤ K!`, so `K!` bounds the search). -/
noncomputable def gNR (K : ℕ) : ℕ :=
  Nat.findGreatest (fun n => canReach (univ : Finset (Equiv.Perm (Fin K))) n) K.factorial

theorem two_pow_le_factorial_of_canReach {n : ℕ}
    (h : canReach (univ : Finset (Equiv.Perm (Fin K))) n) : 2 ^ n ≤ K.factorial := by
  have := two_pow_le_card_of_canReach h
  simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using this

theorem canReach_univ_iff {n : ℕ} :
    canReach (univ : Finset (Equiv.Perm (Fin K))) n ↔ n ≤ gNR K := by
  classical
  constructor
  · intro h
    have h2 := two_pow_le_factorial_of_canReach h
    have hn : n ≤ K.factorial := (Nat.lt_two_pow_self).le.trans h2
    unfold gNR
    exact Nat.le_findGreatest hn h
  · intro h
    have h0 : canReach (univ : Finset (Equiv.Perm (Fin K))) 0 := ⟨1, mem_univ _⟩
    have hg : canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K) := by
      unfold gNR
      exact Nat.findGreatest_spec (Nat.zero_le _) h0
    exact canReach_mono h hg

theorem gNR_spec : canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K) ∧
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K + 1) := by
  refine ⟨canReach_univ_iff.2 le_rfl, fun h => ?_⟩
  have := canReach_univ_iff.1 h
  omega

/-- `2^g(K) ≤ K!`. -/
theorem two_pow_gNR_le : 2 ^ gNR K ≤ K.factorial :=
  two_pow_le_factorial_of_canReach gNR_spec.1

/-- `g` is determined by a reachable depth and an unreachable next depth. -/
theorem gNR_eq_of {t : ℕ} (h1 : canReach (univ : Finset (Equiv.Perm (Fin K))) t)
    (h2 : ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) (t + 1)) : gNR K = t := by
  have a := canReach_univ_iff.1 h1
  have b : ¬ t + 1 ≤ gNR K := fun h => h2 (canReach_univ_iff.2 h)
  omega

section Bound

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (p : F)

theorem Gw_R_le (hq : 0 ≤ 1 - p) (hp : 1 - p ≤ p) :
    ∀ {n : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) n) (w : Equiv.Perm (Fin K) → F) (c : F),
      (∀ σ, 0 ≤ w σ) → (∀ σ, w σ ≤ c) → Gw p payR t w ≤ (2 * p) ^ n * c
  | _, .leaf τ, w, c, _, h1 => by rw [Gw_leaf_R]; simpa using h1 τ
  | n + 1, .game i j h a b, w, c, h0, h1 => by
      rw [Gw_game]
      have hc : 0 ≤ c := (h0 1).trans (h1 1)
      have hw : ∀ (x y : Fin K) σ, w σ * winProb p σ x y ≤ c * p := fun x y σ =>
        mul_le_mul (h1 σ) (winProb_le hp σ x y) (winProb_nonneg hq hp σ x y) hc
      have hw0 : ∀ (x y : Fin K) σ, 0 ≤ w σ * winProb p σ x y := fun x y σ =>
        mul_nonneg (h0 σ) (winProb_nonneg hq hp σ x y)
      have ha := Gw_R_le hq hp a _ (c * p) (hw0 i j) (hw i j)
      have hb := Gw_R_le hq hp b _ (c * p) (hw0 j i) (hw j i)
      calc _ ≤ (2 * p) ^ n * (c * p) + (2 * p) ^ n * (c * p) := add_le_add ha hb
        _ = (2 * p) ^ (n + 1) * c := by ring

theorem filter_mul_eq (hq : 0 ≤ 1 - p) (hp : 1 - p < p) {c : F} (hc : 0 < c)
    (w : Equiv.Perm (Fin K) → F) (h1 : ∀ σ, w σ ≤ c) (i j : Fin K) :
    (univ.filter fun σ => w σ * winProb p σ i j = c * p) =
      (univ.filter fun σ => w σ = c).filter (fun σ => σ i < σ j) := by
  have hp0 : 0 < p := by linarith
  ext σ
  simp only [mem_filter, mem_univ, true_and]
  by_cases h : σ i < σ j
  · have hw : winProb p σ i j = p := if_pos h
    rw [hw]
    simp only [h, and_true]
    constructor
    · intro e; exact mul_right_cancel₀ (ne_of_gt hp0) e
    · intro e; rw [e]
  · have hw : winProb p σ i j = 1 - p := if_neg h
    rw [hw]
    simp only [h, and_false, iff_false]
    intro e
    have : w σ * (1 - p) < c * p :=
      calc w σ * (1 - p) ≤ c * (1 - p) := mul_le_mul_of_nonneg_right (h1 σ) hq
        _ < c * p := mul_lt_mul_of_pos_left hp hc
    exact absurd e (ne_of_lt this)

theorem exists_Gw_R_eq_iff (hq : 0 ≤ 1 - p) (hp : 1 - p < p) :
    ∀ (n : ℕ) (w : Equiv.Perm (Fin K) → F) (c : F), 0 < c → (∀ σ, 0 ≤ w σ) → (∀ σ, w σ ≤ c) →
      ((∃ t : Strategy K (Equiv.Perm (Fin K)) n, Gw p payR t w = (2 * p) ^ n * c) ↔
        canReach (univ.filter fun σ => w σ = c) n)
  | 0, w, c, _, _, _ => by
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | leaf τ =>
          rw [Gw_leaf_R] at ht
          exact ⟨τ, by simpa using ht⟩
      · rintro ⟨τ, hτ⟩
        refine ⟨.leaf τ, ?_⟩
        simp only [mem_filter, mem_univ, true_and] at hτ
        simp [Gw_leaf_R, hτ]
  | n + 1, w, c, hc, h0, h1 => by
      have hp0 : 0 < p := by linarith
      have hcp : 0 < c * p := mul_pos hc hp0
      have hw : ∀ (x y : Fin K) σ, w σ * winProb p σ x y ≤ c * p := fun x y σ =>
        mul_le_mul (h1 σ) (winProb_le hp.le σ x y) (winProb_nonneg hq hp.le σ x y) hc.le
      have hw0 : ∀ (x y : Fin K) σ, 0 ≤ w σ * winProb p σ x y := fun x y σ =>
        mul_nonneg (h0 σ) (winProb_nonneg hq hp.le σ x y)
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | game i j hij a b =>
          rw [Gw_game] at ht
          have ha := Gw_R_le p hq hp.le a _ (c * p) (hw0 i j) (hw i j)
          have hb := Gw_R_le p hq hp.le b _ (c * p) (hw0 j i) (hw j i)
          have e : (2 * p) ^ (n + 1) * c = (2 * p) ^ n * (c * p) + (2 * p) ^ n * (c * p) := by
            ring
          have ea : Gw p payR a (fun σ => w σ * winProb p σ i j) = (2 * p) ^ n * (c * p) := by
            linarith
          have eb : Gw p payR b (fun σ => w σ * winProb p σ j i) = (2 * p) ^ n * (c * p) := by
            linarith
          refine ⟨i, j, ?_, ?_⟩
          · rw [← filter_mul_eq p hq hp hc w h1 i j]
            exact (exists_Gw_R_eq_iff hq hp n _ (c * p) hcp (hw0 i j) (hw i j)).1 ⟨a, ea⟩
          · rw [← filter_mul_eq p hq hp hc w h1 j i]
            exact (exists_Gw_R_eq_iff hq hp n _ (c * p) hcp (hw0 j i) (hw j i)).1 ⟨b, eb⟩
      · rintro ⟨i, j, hi, hj⟩
        have hij : i ≠ j := by
          rintro rfl
          obtain ⟨σ, hσ⟩ := canReach_nonempty hi
          simp at hσ
        rw [← filter_mul_eq p hq hp hc w h1 i j] at hi
        rw [← filter_mul_eq p hq hp hc w h1 j i] at hj
        obtain ⟨a, ha⟩ := (exists_Gw_R_eq_iff hq hp n _ (c * p) hcp (hw0 i j) (hw i j)).2 hi
        obtain ⟨b, hb⟩ := (exists_Gw_R_eq_iff hq hp n _ (c * p) hcp (hw0 j i) (hw j i)).2 hj
        exact ⟨.game i j hij a b, by rw [Gw_game, ha, hb]; ring⟩

theorem successR_eq_Gw {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t = Gw p payR t (fun _ => 1) / (K.factorial : F) :=
  success_eq_Gw RankCorrect p t

/-- **Universal ranking bound.** For `1/2 ≤ p ≤ 1`, every strategy of horizon `N` ranks `K`
players correctly with probability at most `(2p)^N / K!`. -/
theorem successR_le (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {N : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t ≤ (2 * p) ^ N / (K.factorial : F) := by
  rw [successR_eq_Gw]
  have h := Gw_R_le p (by linarith) (by linarith) t (fun _ => 1) 1 (fun _ => zero_le_one)
    (fun _ => le_rfl)
  rw [mul_one] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- **Equality range of the ranking bound.** For `1/2 < p ≤ 1`, some strategy of horizon `N`
attains `(2p)^N / K!` iff `N ≤ g(K)`. -/
theorem exists_successR_eq_iff (hp : 1 / 2 < p) (hp1 : p ≤ 1) {N : ℕ} :
    (∃ t : Strategy K (Equiv.Perm (Fin K)) N, successR p t = (2 * p) ^ N / (K.factorial : F)) ↔
      N ≤ gNR K := by
  have hK : (K.factorial : F) ≠ 0 := by positivity
  have key := exists_Gw_R_eq_iff p (K := K) (by linarith) (by linarith) N (fun _ => 1) 1
    one_pos (fun _ => zero_le_one) (fun _ => le_rfl)
  have hu : (univ.filter fun _ : Equiv.Perm (Fin K) => True) = univ := by ext; simp
  simp only [mul_one, hu] at key
  rw [← canReach_univ_iff, ← key]
  refine exists_congr fun t => ?_
  rw [successR_eq_Gw, div_left_inj' hK]

/-- Paper form: the optimum `P_R(K, N)` equals `(2p)^N / K!` iff `N ≤ g(K)`, and it is at most
`(2p)^N / K!` for every `N`. -/
theorem isOptimalR_bound_iff (hp : 1 / 2 < p) (hp1 : p ≤ 1) {N : ℕ} :
    IsOptimalR p K N ((2 * p) ^ N / (K.factorial : F)) ↔ N ≤ gNR K := by
  unfold IsOptimalR IsOptimal
  rw [← exists_successR_eq_iff p hp hp1]
  exact ⟨fun h => h.2, fun h => ⟨fun t => successR_le p hp.le hp1 t, h⟩⟩

end Bound

end LB
end NoisyTournament
