import MM33LD.W4

/-!
# P2(b): the k-bonacci thresholds `θ_k` increase to 2; the last-game switch points accumulate
at `p = 2/3`

`θ_k` (`k ≥ 3`) is the unique root in `(1, 2)` of `x^(k-1) = x^(k-2) + ... + x + 1`, i.e. of
`h_k(x) = x^k - 2 x^(k-1) + 1 = (x - 1)(x^(k-1) - x^(k-2) - ... - 1)` (golden ratio, tribonacci, ...).

We write `k = m + 1` and use `φ_m(x) = Σ_{i=1}^{m} x^(-i)` (`phi m x`): for `x > 0`,
`x^(k-1) - Σ_{j<k-1} x^j = x^m (1 - φ_m(x))`, and `φ_m` is strictly decreasing on `(0, ∞)`.
Monotonicity of `θ_k` is the referee's fix (`φ_{m+1} = φ_m + x^(-(m+1))`, equivalently
`h_{k+1}(θ_k) = 1 - θ_k < 0`); the limit uses `2 - θ_k = θ_k^(1-k)`.

Combined with LD's `w3_thm4` (after `A` beat `B` in each of the first `k` games, one game left:
every game optimal iff `p (p^k + q^k) ≤ 2 q p^k`, else exactly `A–C`), the switch point is
`p_k = θ_k / (1 + θ_k)`, and these increase strictly to `2/3`.
-/

namespace MM33P2

open Finset Filter Topology NoisyTournament MM33K3

/-- `φ_m(x) = Σ_{i=1}^{m} x^(-i)` -/
noncomputable def phi (m : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range m, x⁻¹ ^ (j + 1)

/-- `h_k(x) = x^k - 2 x^(k-1) + 1` -/
noncomputable def hk (k : ℕ) (x : ℝ) : ℝ := x ^ k - 2 * x ^ (k - 1) + 1

lemma phi_succ (m : ℕ) (x : ℝ) : phi (m + 1) x = phi m x + x⁻¹ ^ (m + 1) := by
  simp [phi, sum_range_succ]

lemma phi_succ' (m : ℕ) (x : ℝ) : phi (m + 1) x = x⁻¹ * (1 + phi m x) := by
  rw [phi, phi, sum_range_succ', mul_add, mul_one, mul_sum, add_comm]
  congr 1
  · simp
  · apply sum_congr rfl; intro j _; ring

/-- `x^m φ_m(x) = Σ_{j<m} x^j` -/
lemma pow_mul_phi (m : ℕ) {x : ℝ} (hx : x ≠ 0) : x ^ m * phi m x = ∑ j ∈ range m, x ^ j := by
  induction m with
  | zero => simp [phi]
  | succ m ih =>
    rw [phi_succ', sum_range_succ, ← ih, pow_succ]
    field_simp
    ring

/-- `(x - 1) φ_m(x) = 1 - x^(-m)` -/
lemma sub_one_mul_phi (m : ℕ) {x : ℝ} (hx : x ≠ 0) : (x - 1) * phi m x = 1 - x⁻¹ ^ m := by
  induction m with
  | zero => simp [phi]
  | succ m ih =>
    rw [phi_succ, mul_add, ih, pow_succ]
    have h := mul_inv_cancel₀ hx
    linear_combination (x⁻¹ ^ m) * h

/-- the k-bonacci form: `h_{m+1}(x) = (x - 1)(x^m - Σ_{j<m} x^j) = (x - 1) x^m (1 - φ_m(x))` -/
lemma hk_eq (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    hk (m + 1) x = (x - 1) * (x ^ m - ∑ j ∈ range m, x ^ j) ∧
    hk (m + 1) x = (x - 1) * x ^ m * (1 - phi m x) := by
  have g : (∑ j ∈ range m, x ^ j) * (x - 1) = x ^ m - 1 := geom_sum_mul x m
  have e1 : hk (m + 1) x = (x - 1) * (x ^ m - ∑ j ∈ range m, x ^ j) := by
    simp only [hk, Nat.add_sub_cancel]
    rw [pow_succ]; linear_combination g
  refine ⟨e1, ?_⟩
  rw [e1, ← pow_mul_phi m hx]; ring

lemma phi_strictAntiOn (m : ℕ) (hm : 1 ≤ m) : StrictAntiOn (phi m) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold phi
  apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
  intro j _
  have h1 : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
  exact pow_lt_pow_left₀ h1 (inv_pos.2 hy).le (by omega)

lemma phi_continuousOn (m : ℕ) : ContinuousOn (phi m) (Set.Ioi 0) := by
  unfold phi
  apply continuousOn_finsetSum
  intro j _
  exact (continuousOn_inv₀.mono (fun x hx => ne_of_gt (Set.mem_Ioi.1 hx))).pow _

lemma phi_one (m : ℕ) : phi m 1 = m := by simp [phi]

lemma phi_two_lt (m : ℕ) : phi m 2 < 1 := by
  induction m with
  | zero => simp [phi]
  | succ m ih => rw [phi_succ']; linarith

lemma exists_unique_root (m : ℕ) (hm : 2 ≤ m) :
    ∃ θ : ℝ, (1 < θ ∧ θ < 2 ∧ phi m θ = 1) ∧ ∀ y : ℝ, 0 < y → phi m y = 1 → y = θ := by
  have hc : ContinuousOn (phi m) (Set.Icc 1 2) :=
    (phi_continuousOn m).mono (fun x hx => lt_of_lt_of_le one_pos hx.1)
  have hmem : (1 : ℝ) ∈ Set.Icc (phi m 2) (phi m 1) := by
    rw [phi_one]; exact ⟨(phi_two_lt m).le, by exact_mod_cast (by omega : 1 ≤ m)⟩
  obtain ⟨θ, hθ, hθ1⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hc hmem
  have h1 : θ ≠ 1 := by
    rintro rfl; rw [phi_one] at hθ1; have : (m : ℝ) ≥ 2 := by exact_mod_cast hm
    linarith
  have h2 : θ ≠ 2 := by rintro rfl; linarith [phi_two_lt m]
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 (Ne.symm h1), lt_of_le_of_ne hθ.2 h2, hθ1⟩, ?_⟩
  intro y hy hy1
  have hθ0 : (0 : ℝ) < θ := by linarith [hθ.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := phi_strictAntiOn m (by omega) hy hθ0 h; linarith
  · have := phi_strictAntiOn m (by omega) hθ0 hy h; linarith

/-- `θ_k` for `k ≥ 3` (the unique positive root of `φ_{k-1} = 1`); junk value `2` for `k < 3` -/
noncomputable def theta (k : ℕ) : ℝ :=
  if h : 3 ≤ k then Classical.choose (exists_unique_root (k - 1) (by omega)) else 2

lemma theta_spec {k : ℕ} (hk3 : 3 ≤ k) :
    (1 < theta k ∧ theta k < 2 ∧ phi (k - 1) (theta k) = 1) ∧
    ∀ y : ℝ, 0 < y → phi (k - 1) y = 1 → y = theta k := by
  have := Classical.choose_spec (exists_unique_root (k - 1) (by omega))
  simp only [theta, hk3, dite_true]
  exact this

/-- **θ_k is the k-bonacci root.** For `k ≥ 3`, `θ_k ∈ (1, 2)` satisfies
`θ^(k-1) = θ^(k-2) + ... + θ + 1` (and `h_k(θ_k) = 0`), and it is the only root in `(1, ∞)`. -/
theorem theta_kbonacci {k : ℕ} (hk3 : 3 ≤ k) :
    1 < theta k ∧ theta k < 2 ∧
    theta k ^ (k - 1) = ∑ j ∈ range (k - 1), theta k ^ j ∧ hk k (theta k) = 0 ∧
    ∀ y : ℝ, 1 < y → y ^ (k - 1) = ∑ j ∈ range (k - 1), y ^ j → y = theta k := by
  obtain ⟨⟨h1, h2, h3⟩, hu⟩ := theta_spec hk3
  have hθ0 : theta k ≠ 0 := by positivity
  have hpm := pow_mul_phi (k - 1) hθ0
  rw [h3, mul_one] at hpm
  refine ⟨h1, h2, hpm, ?_, ?_⟩
  · obtain ⟨-, e⟩ := hk_eq (k - 1) hθ0
    rw [show k - 1 + 1 = k by omega] at e
    rw [e, h3]; ring
  · intro y hy hye
    apply hu y (by linarith)
    have hy0 : y ≠ 0 := by positivity
    have := pow_mul_phi (k - 1) hy0
    rw [← hye] at this
    have hp : y ^ (k - 1) ≠ 0 := pow_ne_zero _ hy0
    have : y ^ (k - 1) * (phi (k - 1) y - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp
    · linarith

/-- for `x > 1`, `k ≥ 3`: `h_k(x) ≤ 0 ↔ x ≤ θ_k` (and `h_k(x) < 0 ↔ x < θ_k`) -/
theorem hk_nonpos_iff {k : ℕ} (hk3 : 3 ≤ k) {x : ℝ} (hx : 1 < x) :
    (hk k x ≤ 0 ↔ x ≤ theta k) ∧ (hk k x < 0 ↔ x < theta k) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := theta_spec hk3
  have hx0 : x ≠ 0 := by positivity
  obtain ⟨-, e⟩ := hk_eq (k - 1) hx0
  rw [show k - 1 + 1 = k by omega] at e
  have hpos : 0 < (x - 1) * x ^ (k - 1) := mul_pos (by linarith) (by positivity)
  have anti := phi_strictAntiOn (k - 1) (by omega)
  have hxm : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hθm : theta k ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  rw [e]
  constructor
  · constructor
    · intro h
      by_contra hc; push Not at hc
      have := anti hθm hxm hc
      have : 0 < (x - 1) * x ^ (k - 1) * (1 - phi (k - 1) x) := mul_pos hpos (by linarith)
      linarith
    · intro h
      have : 1 ≤ phi (k - 1) x := by
        rcases eq_or_lt_of_le h with h | h
        · rw [h, h3]
        · have := anti hxm hθm h; linarith
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)
  · constructor
    · intro h
      by_contra hc; push Not at hc
      have : 1 ≥ phi (k - 1) x := by
        rcases eq_or_lt_of_le hc with h' | h'
        · rw [← h', h3]
        · have := anti hθm hxm h'; linarith
      have : 0 ≤ (x - 1) * x ^ (k - 1) * (1 - phi (k - 1) x) := mul_nonneg hpos.le (by linarith)
      linarith
    · intro h
      have := anti hxm hθm h
      exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- **θ_k increases strictly** (referee's fix): `θ_k < θ_(k+1)` for `k ≥ 3`. -/
theorem theta_lt_succ {k : ℕ} (hk3 : 3 ≤ k) : theta k < theta (k + 1) := by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := theta_spec hk3
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := theta_spec (show 3 ≤ k + 1 by omega)
  rw [show k + 1 - 1 = (k - 1) + 1 by omega, phi_succ] at b3
  have hpos : 0 < (theta (k + 1))⁻¹ ^ (k - 1 + 1) := by positivity
  have hlt : phi (k - 1) (theta (k + 1)) < phi (k - 1) (theta k) := by linarith
  by_contra hc; push Not at hc
  rcases eq_or_lt_of_le hc with h | h
  · rw [h] at hlt; exact lt_irrefl _ hlt
  · have := phi_strictAntiOn (k - 1) (by omega) (Set.mem_Ioi.2 (by linarith))
      (Set.mem_Ioi.2 (by linarith)) h
    linarith

theorem theta_strictMonoOn : StrictMonoOn theta (Set.Ici 3) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  induction b, hab using Nat.le_induction with
  | base => exact theta_lt_succ ha
  | succ n hn ih => exact (ih (by omega)).trans (theta_lt_succ (by omega))

/-- `2 - θ_k = θ_k^(1-k)` -/
lemma two_sub_theta {k : ℕ} (hk3 : 3 ≤ k) : 2 - theta k = (theta k)⁻¹ ^ (k - 1) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := theta_spec hk3
  have := sub_one_mul_phi (k - 1) (show theta k ≠ 0 by positivity)
  rw [h3] at this; linarith

/-- **θ_k → 2.** -/
theorem theta_tendsto : Tendsto theta atTop (𝓝 2) := by
  obtain ⟨⟨t1, t2, -⟩, -⟩ := theta_spec (le_refl 3)
  set c := (theta 3)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ t1
  have hlim : Tendsto (fun k : ℕ => c ^ (k - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (tendsto_sub_atTop_nat 1)
  have hlim2 : Tendsto (fun k : ℕ => 2 - c ^ (k - 1)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim2 tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 3] with k hk
    have e := two_sub_theta hk
    have hle : theta 3 ≤ theta k := theta_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hk) hk
    have : (theta k)⁻¹ ^ (k - 1) ≤ c ^ (k - 1) :=
      pow_le_pow_left₀ (by obtain ⟨⟨a, -, -⟩, -⟩ := theta_spec hk; positivity)
        (inv_anti₀ (by linarith) hle) _
    linarith
  · filter_upwards [eventually_ge_atTop 3] with k hk
    exact (theta_spec hk).1.2.1.le

/-! ## The switch points `p_k = θ_k / (1 + θ_k)` of the last game at "A beat B k times" -/

/-- the switch point in `p` -/
noncomputable def pk (k : ℕ) : ℝ := theta k / (1 + theta k)

lemma odds_le_iff {p y : ℝ} (hp1 : p < 1) (hy : 0 < y) :
    p / (1 - p) ≤ y ↔ p ≤ y / (1 + y) := by
  have hq : 0 < 1 - p := by linarith
  rw [div_le_iff₀ hq, le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

/-- the condition of `w3_thm4` in odds `x = p/q`: `p(p^k + q^k) ≤ 2qp^k ↔ h_k(p/q) ≤ 0` -/
lemma cond_iff_hk (k : ℕ) (hk1 : 1 ≤ k) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    (p * (p ^ k + (1 - p) ^ k) ≤ 2 * (1 - p) * p ^ k ↔ hk k (p / (1 - p)) ≤ 0) := by
  have hq : 0 < 1 - p := by linarith
  have hq' : 1 - p ≠ 0 := ne_of_gt hq
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : p * (p ^ (m + 1) + (1 - p) ^ (m + 1)) - 2 * (1 - p) * p ^ (m + 1) =
      (1 - p) ^ (m + 2) * (p / (1 - p)) * hk (m + 1) (p / (1 - p)) := by
    have hx : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ p hq'
    simp only [hk, Nat.add_sub_cancel]
    generalize p / (1 - p) = X at hx ⊢
    generalize 1 - p = Q at hx ⊢
    rw [← hx]; ring
  have hpos : 0 < (1 - p) ^ (m + 2) * (p / (1 - p)) := by positivity
  constructor
  · intro h
    have : (1 - p) ^ (m + 2) * (p / (1 - p)) * hk (m + 1) (p / (1 - p)) ≤ 0 := by linarith
    by_contra hc; push Not at hc
    have := mul_pos hpos hc; linarith
  · intro h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    linarith

lemma pk_bounds {k : ℕ} (hk3 : 3 ≤ k) : 1 / 2 < pk k ∧ pk k < 2 / 3 := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := theta_spec hk3
  unfold pk
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- **P2(b): the switch points of the optimal last game accumulate at `p = 2/3`.**
For every `k ≥ 3` let `p_k = θ_k/(1+θ_k)` (`θ_k` the k-bonacci root, `theta_kbonacci`). Then
(i) `1/2 < p_k < 2/3`; (ii) `p_k` is strictly increasing; (iii) `p_k → 2/3`; and (iv) at the state
reached after `A` beat `B` in each of the first `k` games (`allAB k`, all-`A`-wins path), with one
game left, for every `p ∈ (1/2, 1)`: if `p ≤ p_k` every game is an optimal last game, and if
`p > p_k` exactly the game `A–C` is (LD's `IsOptGame`, against the shared model). -/
theorem w3_switch_points_accumulate :
    (∀ k, 3 ≤ k → 1 / 2 < pk k ∧ pk k < 2 / 3) ∧
    StrictMonoOn pk (Set.Ici 3) ∧
    Tendsto pk atTop (𝓝 (2 / 3)) ∧
    ∀ k, 3 ≤ k → ∀ p : ℝ, 1 / 2 < p → p < 1 → ∀ i j : Fin 3, i ≠ j →
      (p ≤ pk k → IsOptGame p (allAB k) (fun _ => true) i j) ∧
      (pk k < p → (IsOptGame p (allAB k) (fun _ => true) i j ↔
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) := by
  refine ⟨fun k hk => pk_bounds hk, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ta := theta_strictMonoOn ha hb hab
    obtain ⟨⟨a1, -, -⟩, -⟩ := theta_spec (Set.mem_Ici.1 ha)
    obtain ⟨⟨b1, -, -⟩, -⟩ := theta_spec (Set.mem_Ici.1 hb)
    unfold pk
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · have : Tendsto (fun k => theta k / (1 + theta k)) atTop (𝓝 (2 / (1 + 2))) :=
      theta_tendsto.div (tendsto_const_nhds.add theta_tendsto) (by norm_num)
    norm_num at this
    exact this
  · intro k hk p hp hp1 i j hij
    obtain ⟨⟨h1, -, -⟩, -⟩ := theta_spec hk
    have hq : 0 < 1 - p := by linarith
    have hx : 1 < p / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
    obtain ⟨A, B⟩ := w3_thm4 p hp hp1 k (by omega) i j hij
    have hc := cond_iff_hk k (by omega) hp hp1
    have hn := (hk_nonpos_iff hk hx).1
    have ho := odds_le_iff (y := theta k) hp1 (by linarith)
    constructor
    · intro hpk
      exact A (hc.2 (hn.2 (ho.2 hpk)))
    · intro hpk
      apply B
      by_contra hc'
      push Not at hc'
      exact absurd (ho.1 (hn.1 (hc.1 hc'))) (not_le.2 hpk)

/-- for `k = 1, 2` there is no switch: `A–C` is the unique optimal last game for every `p`. -/
theorem w3_no_switch_small (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1)
    (i j : Fin 3) (hij : i ≠ j) :
    IsOptGame p (allAB k) (fun _ => true) i j ↔ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  have hq : 0 < 1 - p := by linarith
  have hx : 1 < p / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
  apply (w3_thm4 p hp hp1 k hk1 i j hij).2
  by_contra hc; push Not at hc
  have := (cond_iff_hk k hk1 hp hp1).1 hc
  interval_cases k <;> simp only [MM33P2.hk] at this <;> norm_num at this <;> nlinarith

end MM33P2
