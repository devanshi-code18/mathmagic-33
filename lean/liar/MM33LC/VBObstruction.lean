import NoisyTournaments.VolumeBound
import MM33LC.Bridge
import MM33LC.SortCert

/-!
# Q4, Theorem C: when the ranking volume bound cannot be attained

Shared model: LA's `NoisyTournaments/Defs.lean` (identical in every project). The volume bound is
LA's `vb_R` (`NoisyTournaments/VolumeBound.lean`, copied verbatim from the tables project):
`successR p t ≤ (K!)⁻¹ · topSum p K! N 2^N`, the sum of the `2^N` largest entries of the multiset
`{p^(N-j) (1-p)^j with multiplicity K!·C(N,j)}`.

**Theorem C** (`vb_R_strict`, `vb_R_obstruction`). If `K!·Σ_{i ≤ e} C(N,i) ≤ 2^N` and no horizon-`N`
strategy sorts `K` players with at most `e` lies (in particular if `N < K·e + S(K)`, by `liar_lower`),
then for every `1/2 < p < 1` every horizon-`N` ranking strategy has success strictly below the
volume bound.

Proof idea: the success is `(K!)⁻¹ Σ_j a_j f_j` with `a_j` the number of (order, path) pairs at `j`
upsets that the strategy names correctly and `f_j = p^(N-j)(1-p)^j` strictly decreasing; the bound is
the same sum with the greedy counts `b_j`. Prefix sums satisfy `Σ_{j<k} a_j ≤ Σ_{j<k} b_j` (LA's
argument). A strategy that does not correct `e` lies misnames some pair at `≤ e` upsets, so the
prefix inequality is strict at `k = e + 1` (where `Σ_{j ≤ e} b_j = K!·Σ_{i≤e} C(N,i)` by the count
hypothesis), and Abel summation turns that into a strict inequality.
-/

namespace NoisyTournament.Q4

open Finset

section Abel

/-- Abel summation on `range (n + 1)`. -/
theorem abel_range {F : Type*} [Field F] (c f : ℕ → F) : ∀ n : ℕ,
    ∑ j ∈ range (n + 1), c j * f j =
      ∑ k ∈ range n, (∑ j ∈ range (k + 1), c j) * (f k - f (k + 1)) +
        (∑ j ∈ range (n + 1), c j) * f n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => c j * f j) (n + 1), ih,
      Finset.sum_range_succ (fun k => (∑ j ∈ range (k + 1), c j) * (f k - f (k + 1))) n,
      Finset.sum_range_succ c (n + 1)]
    ring

/-- Strict prefix domination against a nonnegative antitone weight. -/
theorem sum_mul_lt_of_prefix {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b f : ℕ → F) (n : ℕ)
    (hpre : ∀ k ≤ n + 1, ∑ j ∈ range k, a j ≤ ∑ j ∈ range k, b j)
    (hnn : 0 ≤ f n) (hanti : ∀ k < n, f (k + 1) ≤ f k)
    (k0 : ℕ) (hk0 : k0 < n)
    (hstrict : ∑ j ∈ range (k0 + 1), a j < ∑ j ∈ range (k0 + 1), b j)
    (hf : f (k0 + 1) < f k0) :
    ∑ j ∈ range (n + 1), a j * f j < ∑ j ∈ range (n + 1), b j * f j := by
  have key : ∑ j ∈ range (n + 1), b j * f j - ∑ j ∈ range (n + 1), a j * f j =
      ∑ k ∈ range n, (∑ j ∈ range (k + 1), (b j - a j)) * (f k - f (k + 1)) +
        (∑ j ∈ range (n + 1), (b j - a j)) * f n := by
    rw [← abel_range (fun j => b j - a j) f n, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hD : ∀ k ≤ n + 1, 0 ≤ ∑ j ∈ range k, (b j - a j) := by
    intro k hk
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (hpre k hk)
  have hpos : 0 < ∑ k ∈ range n, (∑ j ∈ range (k + 1), (b j - a j)) * (f k - f (k + 1)) := by
    apply Finset.sum_pos'
    · intro k hk
      have hk' := mem_range.mp hk
      exact mul_nonneg (hD (k + 1) (by omega)) (sub_nonneg.mpr (hanti k hk'))
    · refine ⟨k0, mem_range.mpr hk0, mul_pos ?_ (sub_pos.mpr hf)⟩
      rw [Finset.sum_sub_distrib]
      exact sub_pos.mpr hstrict
  have hlast : 0 ≤ (∑ j ∈ range (n + 1), (b j - a j)) * f n := mul_nonneg (hD (n + 1) le_rfl) hnn
  linarith

end Abel

variable {K : ℕ}

/-- **Theorem C (strict volume bound).** If `K!·Σ_{i ≤ e} C(N,i) ≤ 2^N` and the strategy `t` does
not sort with `e` lies, then its ranking success is strictly below the volume bound, for every
`1/2 < p < 1`. -/
theorem vb_R_strict {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) (hK : 2 ≤ K) {N e : ℕ}
    (hcount : K.factorial * ∑ i ∈ range (e + 1), N.choose i ≤ 2 ^ N)
    (t : Strategy K (Equiv.Perm (Fin K)) N) (ht : ¬ LiarSorts e t) :
    successR p t < ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) := by
  have hfac2 : 2 ≤ K.factorial :=
    le_trans (by decide : 2 ≤ (2 : ℕ).factorial) (Nat.factorial_le hK)
  have heN : e < N := by
    by_contra h
    push Not at h
    have h1 : ∑ i ∈ range (N + 1), N.choose i ≤ ∑ i ∈ range (e + 1), N.choose i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [Nat.sum_range_choose] at h1
    have h3 : 0 < 2 ^ N := by positivity
    have h4 : K.factorial * 2 ^ N ≤ 2 ^ N := le_trans (Nat.mul_le_mul_left _ h1) hcount
    nlinarith
  obtain ⟨σ0, ω0, hu0, hg0⟩ : ∃ σ ω, t.upsets σ ω ≤ e ∧ t.leafGuess ω ≠ σ := by
    unfold LiarSorts at ht
    push Not at ht
    exact ht
  set S : Equiv.Perm (Fin K) → Finset (Fin N → Bool) :=
    fun σ => univ.filter fun ω => RankCorrect (t.leafGuess ω) σ with hS
  set f : ℕ → F := fun j => p ^ (N - j) * (1 - p) ^ j with hf
  set a : ℕ → F := fun j => ((∑ σ, #((S σ).filter fun ω => t.upsets σ ω = j) : ℕ) : F) with ha
  set b : ℕ → F := fun j => (gcoef K.factorial N (2 ^ N) j : F) with hb
  have hsucc : successR p t = ((K.factorial : ℕ) : F)⁻¹ * ∑ j ∈ range (N + 1), a j * f j := by
    unfold successR success
    congr 1
    rw [Finset.sum_congr rfl (fun σ _ => (Finset.sum_filter _ _).symm)]
    rw [Finset.sum_congr rfl (fun σ _ => sum_pathProb_eq p σ t (S σ)), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [ha, hf]
    push_cast
    rw [Finset.sum_mul]
  have hvb : topSum p K.factorial N (2 ^ N) = ∑ j ∈ range (N + 1), b j * f j :=
    topSum_eq p _ _ _
  rw [hsucc, hvb]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos K))
  have hA : ∀ k, ∑ j ∈ range k, a j =
      ((∑ σ, #((S σ).filter fun ω => t.upsets σ ω < k) : ℕ) : F) := by
    intro k
    simp only [ha]
    rw [← Nat.cast_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl (fun σ _ => sum_card_level σ t (S σ) k)
  have hB : ∀ k, ∑ j ∈ range k, b j =
      ((min (2 ^ N) (K.factorial * ∑ i ∈ range k, N.choose i) : ℕ) : F) := by
    intro k
    simp only [hb]
    rw [← Nat.cast_sum, sum_gcoef]
  have hcnt : ∀ k, (∑ σ : Equiv.Perm (Fin K), #(univ.filter fun ω => t.upsets σ ω < k)) =
      K.factorial * ∑ i ∈ range k, N.choose i := by
    intro k
    rw [Finset.sum_congr rfl (fun σ _ => card_upsets_lt σ t k)]
    simp [Finset.sum_const, Fintype.card_perm]
  have hsub : ∀ k σ, (S σ).filter (fun ω => t.upsets σ ω < k) ⊆
      univ.filter (fun ω => t.upsets σ ω < k) :=
    fun k σ => Finset.monotone_filter_left _ (Finset.filter_subset _ _)
  have hle1 : ∀ k, (∑ σ, #((S σ).filter fun ω => t.upsets σ ω < k)) ≤ 2 ^ N := by
    intro k
    calc (∑ σ, #((S σ).filter fun ω => t.upsets σ ω < k))
        ≤ ∑ σ, #(univ.filter fun ω => t.leafGuess ω = σ) :=
          Finset.sum_le_sum (fun σ _ => Finset.card_le_card (Finset.filter_subset _ _))
      _ = #(univ : Finset (Fin N → Bool)) :=
          (card_eq_sum_card_fiberwise (fun ω _ => mem_univ (t.leafGuess ω))).symm
      _ = 2 ^ N := card_paths N
  have hle2 : ∀ k, (∑ σ, #((S σ).filter fun ω => t.upsets σ ω < k)) ≤
      K.factorial * ∑ i ∈ range k, N.choose i := by
    intro k
    rw [← hcnt k]
    exact Finset.sum_le_sum (fun σ _ => Finset.card_le_card (hsub k σ))
  have hlt : (∑ σ, #((S σ).filter fun ω => t.upsets σ ω < e + 1)) <
      K.factorial * ∑ i ∈ range (e + 1), N.choose i := by
    rw [← hcnt (e + 1)]
    apply Finset.sum_lt_sum
    · intro σ _
      exact Finset.card_le_card (hsub (e + 1) σ)
    · refine ⟨σ0, mem_univ _, Finset.card_lt_card ?_⟩
      refine (Finset.ssubset_iff_of_subset (hsub (e + 1) σ0)).mpr ⟨ω0, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        omega
      · intro h
        exact hg0 (mem_filter.mp (mem_filter.mp h).1).2
  have hq0 : 0 < 1 - p := sub_pos.mpr hp2
  have hp0 : 0 < p := by linarith
  apply sum_mul_lt_of_prefix a b f N
  · intro k _
    rw [hA, hB]
    exact_mod_cast le_min (hle1 k) (hle2 k)
  · exact mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg hq0.le _)
  · intro k hk
    exact wt_succ_le hp1.le hp2.le (by omega)
  · exact heN
  · rw [hA, hB]
    have hmin : min (2 ^ N) (K.factorial * ∑ i ∈ range (e + 1), N.choose i) =
        K.factorial * ∑ i ∈ range (e + 1), N.choose i := min_eq_right hcount
    rw [hmin]
    exact_mod_cast hlt
  · have hqp : 1 - p < p := by linarith
    simp only [hf]
    rw [show N - e = N - (e + 1) + 1 by omega, pow_succ, pow_succ]
    have hpos : 0 < p ^ (N - (e + 1)) * (1 - p) ^ e := mul_pos (pow_pos hp0 _) (pow_pos hq0 _)
    nlinarith [mul_lt_mul_of_pos_left hqp hpos]

/-- A horizon below the liar number cannot sort with `e` lies. -/
theorem not_liarSorts_of_lt {N e : ℕ} (hN : N < liarNumber K e)
    (t : Strategy K (Equiv.Perm (Fin K)) N) : ¬ LiarSorts e t := by
  intro ht
  have hmem : N ∈ {n | LiarSortable K e n} := ⟨t, ht⟩
  have := Nat.sInf_le hmem
  unfold liarNumber at hN
  omega

/-- **Theorem C.** If `K!·Σ_{i ≤ e} C(N,i) ≤ 2^N` and `N < N_K(e)`, no horizon-`N` ranking strategy
attains the volume bound, for any `1/2 < p < 1`. -/
theorem vb_R_obstruction {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) (hK : 2 ≤ K) {N e : ℕ}
    (hcount : K.factorial * ∑ i ∈ range (e + 1), N.choose i ≤ 2 ^ N)
    (hN : N < liarNumber K e) (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t < ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) :=
  vb_R_strict hp1 hp2 hK hcount t (not_liarSorts_of_lt hN t)

/-- **Theorem C, liar-lower-bound form.** If `K!·Σ_{i ≤ e} C(N,i) ≤ 2^N` and `N < K·e + S(K)`, no
horizon-`N` ranking strategy attains the volume bound. -/
theorem vb_R_obstruction' {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) (hK : 2 ≤ K) {N e : ℕ}
    (hcount : K.factorial * ∑ i ∈ range (e + 1), N.choose i ≤ 2 ^ N)
    (hN : N < K * e + sortingNumber K) (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t < ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) :=
  vb_R_obstruction hp1 hp2 hK hcount (lt_of_lt_of_le hN (MM33LC.Bridge.liar_lower K e hK)) t

/-! ## Large horizons: the obstruction always applies -/

/-- `S(K) > d` whenever `2^d < K!` (information bound, kernel). -/
theorem sortingNumber_gt {K d : ℕ} (hK : 2 ≤ K) (hd : 2 ^ d < K.factorial) : d < sortingNumber K := by
  rw [MM33LC.Bridge.shared_sortingNumber_eq hK]
  exact MM33LC.depth_lt_S_of_factorial K d hd

/-- Theorem C with the sorting number replaced by the information bound `2^d < K!`. -/
theorem vb_R_obs_d {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {K N e d : ℕ} (hK : 2 ≤ K) (hd : 2 ^ d < K.factorial)
    (hN : N ≤ K * e + d)
    (hcount : K.factorial * ∑ i ∈ range (e + 1), N.choose i ≤ 2 ^ N)
    (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t < ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) := by
  have := sortingNumber_gt hK hd
  exact vb_R_obstruction' hp1 hp2 hK hcount (by omega) t

/-- Chernoff-type tail bound: `r^(N-m) · Σ_{i ≤ m} C(N,i) ≤ (r+1)^N` for `r ≥ 1`, `m ≤ N`. -/
theorem binom_tail_le (r N m : ℕ) (hr : 1 ≤ r) (hm : m ≤ N) :
    r ^ (N - m) * ∑ i ∈ range (m + 1), N.choose i ≤ (r + 1) ^ N := by
  have h4 : ∑ i ∈ range (N + 1), N.choose i * r ^ (N - i) = (r + 1) ^ N := by
    rw [add_comm r 1, add_pow]
    exact Finset.sum_congr rfl (fun i _ => by rw [one_pow, one_mul, mul_comm]; push_cast; ring)
  calc r ^ (N - m) * ∑ i ∈ range (m + 1), N.choose i
      = ∑ i ∈ range (m + 1), N.choose i * r ^ (N - m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ range (m + 1), N.choose i * r ^ (N - i) :=
        Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hr (by have := mem_range.mp hi; omega)))
    _ ≤ ∑ i ∈ range (N + 1), N.choose i * r ^ (N - i) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = (r + 1) ^ N := h4

theorem pow_ratio_ge {c A B q0 : ℕ} (hAB : A ≤ B) (hbase : c * A ^ q0 ≤ B ^ q0) :
    ∀ q, q0 ≤ q → c * A ^ q ≤ B ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact hbase
  | succ q _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih hAB

/-- **Theorem C, large horizons.** If `(r+1)^K ≤ 2^K r^(K-1)` and `K!·((r+1)^K)^q0 ≤ (2^K r^(K-1))^q0`
(with `r ≥ 1`) and `K ≤ S(K)`, then for every `N ≥ K·q0` no ranking strategy attains the volume
bound (take `e = ⌊N/K⌋`). -/
theorem vb_R_obstruction_large {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p : F} (hp1 : 1 / 2 < p) (hp2 : p < 1) {K r q0 : ℕ} (hK : 2 ≤ K)
    (hS : K ≤ sortingNumber K) (hr : 1 ≤ r) (hrho : (r + 1) ^ K ≤ 2 ^ K * r ^ (K - 1))
    (hbase : K.factorial * ((r + 1) ^ K) ^ q0 ≤ (2 ^ K * r ^ (K - 1)) ^ q0)
    {N : ℕ} (hN : K * q0 ≤ N) (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t < ((K.factorial : ℕ) : F)⁻¹ * topSum p K.factorial N (2 ^ N) := by
  have hK0 : 0 < K := by omega
  obtain ⟨q, s, hs, hNqs⟩ : ∃ q s, s < K ∧ N = K * q + s :=
    ⟨N / K, N % K, Nat.mod_lt _ hK0, (Nat.div_add_mod N K).symm⟩
  have hq : q0 ≤ q := by
    by_contra h
    push Not at h
    have : K * q + s < K * q0 := by
      have := Nat.mul_le_mul_left K (show q + 1 ≤ q0 by omega)
      nlinarith
    omega
  have hqN : q ≤ N := by nlinarith
  have hNq : N - q = (K - 1) * q + s := by
    rw [hNqs, Nat.sub_one_mul]
    have : q ≤ K * q := Nat.le_mul_of_pos_left q hK0
    omega
  have hpow := pow_ratio_ge hrho hbase q hq
  have h1 : K.factorial * (r + 1) ^ N ≤ 2 ^ N * r ^ (N - q) := by
    have hs' : (r + 1) ^ s ≤ (2 * r) ^ s := Nat.pow_le_pow_left (by omega) s
    calc K.factorial * (r + 1) ^ N
        = (K.factorial * ((r + 1) ^ K) ^ q) * (r + 1) ^ s := by
          rw [hNqs, pow_add, pow_mul]; ring
      _ ≤ (2 ^ K * r ^ (K - 1)) ^ q * (2 * r) ^ s := Nat.mul_le_mul hpow hs'
      _ = 2 ^ N * r ^ (N - q) := by
          rw [hNq, hNqs, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ring
  have htail := binom_tail_le r N q hr hqN
  have hrpos : 0 < r ^ (N - q) := Nat.pow_pos (by omega)
  have hcount : K.factorial * ∑ i ∈ range (q + 1), N.choose i ≤ 2 ^ N := by
    have h2 : r ^ (N - q) * (K.factorial * ∑ i ∈ range (q + 1), N.choose i) ≤
        r ^ (N - q) * 2 ^ N := by
      calc r ^ (N - q) * (K.factorial * ∑ i ∈ range (q + 1), N.choose i)
          = K.factorial * (r ^ (N - q) * ∑ i ∈ range (q + 1), N.choose i) := by ring
        _ ≤ K.factorial * (r + 1) ^ N := Nat.mul_le_mul_left _ htail
        _ ≤ 2 ^ N * r ^ (N - q) := h1
        _ = r ^ (N - q) * 2 ^ N := by ring
    exact Nat.le_of_mul_le_mul_left h2 hrpos
  exact vb_R_obstruction' hp1 hp2 hK hcount (by omega) t

end NoisyTournament.Q4
