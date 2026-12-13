import MM33LD.Bridge

/-!
# Theorem 6: the min-margin policy is optimal for K = 3 ranking

Stated against the shared model (`NoisyTournaments.Defs`): for every `p ∈ (1/2, 1)` (over any
linearly ordered field) and every horizon `N`, every strategy that plays a minimum-margin game at
every node (any tie-breaking) and guesses a maximum-likelihood order at every leaf attains the
optimal ranking success probability; such a strategy exists (`mmTree`), and it does not depend
on `p`. State version: from every state (any vector of net wins) and for every number of games
left and every nondecreasing payoff of `S*`, a minimum-margin game followed by optimal play is
optimal.
-/

namespace MM33K3

open Finset NoisyTournament

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ### net wins -/

/-- the state of a vector of net wins `d = (d_AB, d_AC, d_BC)`: the `S`-values of the reference
orders `ABC`, `ACB`, `BAC` -/
def W (dAB dAC dBC : ℤ) : V3 := ⟨dAB + dAC + dBC, dAB + dAC - dBC, -dAB + dAC + dBC⟩

lemma par_W (dAB dAC dBC : ℤ) : Par (W dAB dAC dBC) := by simp only [Par, W]; omega

/-- every state of equal parity is the state of a vector of net wins -/
lemma W_surj (w : V3) (hw : Par w) : ∃ dAB dAC dBC, W dAB dAC dBC = w := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨(w.a - w.c) / 2, (w.b + w.c) / 2, (w.a - w.b) / 2, ?_⟩
  ext <;> simp only [W] <;> omega

lemma res_W : res 0 1 = W 1 0 0 ∧ res 0 2 = W 0 1 0 ∧ res 1 2 = W 0 0 1 ∧
    res 1 0 = W (-1) 0 0 ∧ res 2 0 = W 0 (-1) 0 ∧ res 2 1 = W 0 0 (-1) := by decide

lemma par_zero : Par (0 : V3) := by simp [Par]

/-! ### the min-margin strategy -/

/-- first game of minimum margin in the order `A–C`, `A–B`, `B–C` -/
def bestK (w : V3) : Fin 3 := if GoodT w 0 then 0 else if GoodT w 1 then 1 else 2

lemma goodT_bestK (w : V3) : GoodT w (bestK w) := by
  obtain ⟨k, hk⟩ := exists_goodT w
  unfold bestK
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases k
    · exact absurd hk h0
    · exact absurd hk h1
    · exact hk

def kp : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

def kq : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 2

lemma kpq_ne : ∀ k, kp k ≠ kq k := by decide
lemma kpq_res : ∀ k, res (kp k) (kq k) = (tg k).v := by decide

/-- the min-margin strategy from state `w` with `n` games left (leaf guess: a
maximum-likelihood order) -/
def mmTree : (n : ℕ) → V3 → Strategy 3 Ord3 n
  | 0, w => .leaf (mle w)
  | n + 1, w => .game (kp (bestK w)) (kq (bestK w)) (kpq_ne _)
      (mmTree n (w + res (kp (bestK w)) (kq (bestK w))))
      (mmTree n (w + res (kq (bestK w)) (kp (bestK w))))

lemma marginO_min_of_goodT (w : V3) (k : Fin 3) (hk : GoodT w k) :
    ∀ i' j' : Fin 3, i' ≠ j' → marginO w (kp k) (kq k) ≤ marginO w i' j' := by
  intro i' j' h'
  rw [marginO_eq w _ _ (kpq_ne k), kpq_res, marginO_eq w _ _ h']
  obtain ⟨k', hk' | hk'⟩ := res_game i' j' h'
  · rw [hk']; exact hk k'
  · rw [hk', margin_neg]; exact hk k'

theorem isMM_mmTree : ∀ (n : ℕ) (w : V3), IsMM w (mmTree n w) := by
  intro n
  induction n with
  | zero => intro w; trivial
  | succ n ih =>
    intro w
    exact ⟨marginO_min_of_goodT w _ (goodT_bestK w), ih _, ih _⟩

theorem isMLE_mmTree : ∀ (n : ℕ) (w : V3), IsMLE w (mmTree n w) := by
  intro n
  induction n with
  | zero =>
    intro w
    show ∀ σ, Sv σ w ≤ Sv (mle w) w
    intro σ; rw [Sv_mle]; exact Sv_le_top σ w
  | succ n ih => intro w; exact ⟨ih _, ih _⟩

/-! ### Theorem 6 -/

/-- the optimal K = 3 ranking success probability with horizon `N` -/
noncomputable def optR3 (p : F) (N : ℕ) : F := (6 : F)⁻¹ * VT (ψN p N) N 0

theorem successR_le_optR3 (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ)
    (t : Strategy 3 Ord3 N) : successR p t ≤ optR3 p N := by
  rw [successR_eq_H, optR3]
  have h1 : (fun _ : Ord3 => (1 : F)) = fun σ => p ^ (fun _ => 0 : Ord3 → ℕ) σ * (1 - p) ^ (fun _ => 0 : Ord3 → ℕ) σ := by
    funext σ; simp
  rw [h1]
  have := (H_le_TV p hp hp1.le t (fun _ => 0) (fun _ => 0) 0 0 (fun _ => rfl)
    (fun σ => by simp [Sv_zero])).1
  rw [Nat.zero_add] at this
  apply mul_le_mul_of_nonneg_left (this.trans (TV_le_VT _ t 0)) (by norm_num)

theorem successR_eq_optR3 (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ)
    (t : Strategy 3 Ord3 N) (hmm : IsMM 0 t) (hmle : IsMLE 0 t) : successR p t = optR3 p N := by
  rw [successR_eq_H, optR3]
  have h1 : (fun _ : Ord3 => (1 : F)) = fun σ => p ^ (fun _ => 0 : Ord3 → ℕ) σ * (1 - p) ^ (fun _ => 0 : Ord3 → ℕ) σ := by
    funext σ; simp
  rw [h1]
  have := (H_le_TV p hp hp1.le t (fun _ => 0) (fun _ => 0) 0 0 (fun _ => rfl)
    (fun σ => by simp [Sv_zero])).2 hmle
  rw [Nat.zero_add] at this
  rw [this, TV_eq_VT_of_IsMM _ (ψN_mono p hp hp1.le N) t 0 par_zero hmm]

/-- **Theorem 6 (K = 3 ranking).** For every `p ∈ (1/2, 1)` and every horizon `N`, every
strategy that plays a minimum-margin game at every node (margin = difference of the best
`S`-values on the two sides of the game, `marginO`; any tie-breaking) and guesses a
maximum-likelihood order at every leaf is optimal: its success probability is the optimum over
all horizon-`N` strategies. -/
theorem k3_minMargin_optimal (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ)
    (t : Strategy 3 Ord3 N) (hmm : IsMM 0 t) (hmle : IsMLE 0 t) :
    IsOptimalR p 3 N (successR p t) := by
  rw [successR_eq_optR3 p hp hp1 N t hmm hmle]
  exact ⟨fun t' => successR_le_optR3 p hp hp1 N t', ⟨t, successR_eq_optR3 p hp hp1 N t hmm hmle⟩⟩

/-- such a strategy exists, and the same tree works for every `p` -/
theorem k3_minMargin_exists (N : ℕ) : ∃ t : Strategy 3 Ord3 N, IsMM 0 t ∧ IsMLE 0 t :=
  ⟨mmTree N 0, isMM_mmTree N 0, isMLE_mmTree N 0⟩

theorem k3_isOptimalR (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    IsOptimalR p 3 N (optR3 p N) := by
  have := k3_minMargin_optimal p hp hp1 N (mmTree N 0) (isMM_mmTree N 0) (isMLE_mmTree N 0)
  rwa [successR_eq_optR3 p hp hp1 N _ (isMM_mmTree N 0) (isMLE_mmTree N 0)] at this

/-- **Theorem 6, state version.** At every state (the vector of net wins `d`, reachable or not),
for every number `r + 1` of games left and every nondecreasing leaf payoff `ψ` of
`S* = max_σ S_σ`, playing any minimum-margin game `{i, j}` and then the min-margin strategy is
optimal among all strategies with `r + 1` games. -/
theorem k3_minMargin_optimal_state (ψ : ℤ → F) (hψ : Monotone ψ) (r : ℕ) (dAB dAC dBC : ℤ)
    (i j : Fin 3) (h : i ≠ j)
    (hmin : ∀ i' j' : Fin 3, i' ≠ j' → marginO (W dAB dAC dBC) i j ≤ marginO (W dAB dAC dBC) i' j')
    (t : Strategy 3 Ord3 (r + 1)) :
    TV ψ (W dAB dAC dBC) t ≤
      TV ψ (W dAB dAC dBC) (.game i j h (mmTree r (W dAB dAC dBC + res i j))
        (mmTree r (W dAB dAC dBC + res j i))) := by
  set w := W dAB dAC dBC
  have hw : Par w := par_W dAB dAC dBC
  have e : TV ψ w (.game i j h (mmTree r (w + res i j)) (mmTree r (w + res j i))) =
      VT ψ (r + 1) w := by
    apply TV_eq_VT_of_IsMM ψ hψ _ w hw
    exact ⟨hmin, isMM_mmTree r _, isMM_mmTree r _⟩
  rw [e]
  exact TV_le_VT ψ t w

end MM33K3
