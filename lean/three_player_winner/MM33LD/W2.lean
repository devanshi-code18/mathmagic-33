import MM33LD.W7

/-!
# K = 3 winner with one game left (T2 Theorem 2) and p-independence for `p ≥ 2/3` (Theorem 8(b))

At the leaf of a path `ω` of any strategy, consider one more game `{i, j}` with the best guesses
after each result; its value is `oneVal p t ω i j = max_{g₁,g₂} extVal p t ω i j g₁ g₂`
(`extVal` is exactly the leaf's contribution to `successW`, `successW_append`).
With `W_y = postW y`, `Wmax = max_y W_y`, `M2 = max over pairs of W_y + W_z`:

* **Theorem 2.** `{i, j}` is an optimal last game iff `p·M2 ≤ Wmax` (then every game is optimal)
  or `W_i + W_j = M2` (the game separates the two most likely winners).
* **Theorem 8(b).** For `p, p' ∈ [2/3, 1)` the set of optimal last games is the same.
-/

namespace MM33K3

open Finset NoisyTournament

variable {F : Type*} [Field F]

lemma sum_winner (y : Fin 3) (h : Ord3 → F) :
    ∑ σ : Ord3, (if WinnerCorrect y σ then h σ else 0) = h (top1 y) + h (top2 y) := by
  rw [Finset.sum_eq_add_of_mem (top1 y) (top2 y) (mem_univ _) (mem_univ _) (top12_ne y)]
  · simp [(winner_orders y (top1 y)).2 (Or.inl rfl), (winner_orders y (top2 y)).2 (Or.inr rfl)]
  · intro c _ hc
    have : ¬ WinnerCorrect y c := by rw [winner_orders]; tauto
    simp [this]

/-- weight of guess `g` after "`i` beats `j`" -/
def Cw (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j g : Fin 3) : F :=
  ∑ σ : Ord3, if WinnerCorrect g σ then pathProb p σ t ω * winProb p σ i j else 0

lemma extVal_eq (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j g1 g2 : Fin 3) :
    extVal p t ω i j g1 g2 = Cw p t ω i j g1 + Cw p t ω j i g2 := by
  unfold extVal Cw; rw [Finset.sum_add_distrib]

/-- value of the last game `{i, j}` with the best guesses -/
def oneVal (p : F) [LinearOrder F] {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool)
    (i j : Fin 3) : F :=
  univ.sup' univ_nonempty (fun gg : Fin 3 × Fin 3 => extVal p t ω i j gg.1 gg.2)

/-- `{i, j}` is an optimal last game -/
def IsOptGame (p : F) [LinearOrder F] {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool)
    (i j : Fin 3) : Prop :=
  ∀ i' j' : Fin 3, i' ≠ j' → oneVal p t ω i' j' ≤ oneVal p t ω i j

/-- largest sum of two distinct posterior weights -/
def M2 (p : F) [LinearOrder F] {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) : F :=
  max (max (postW p t ω 0 + postW p t ω 1) (postW p t ω 0 + postW p t ω 2))
    (postW p t ω 1 + postW p t ω 2)

/-- largest posterior weight -/
def Wmax (p : F) [LinearOrder F] {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) : F :=
  max (max (postW p t ω 0) (postW p t ω 1)) (postW p t ω 2)

/-- the third player -/
def third (i j : Fin 3) : Fin 3 := 3 - i - j

lemma third_spec : ∀ i j : Fin 3, i ≠ j → third i j ≠ i ∧ third i j ≠ j ∧
    ∀ y : Fin 3, y = i ∨ y = j ∨ y = third i j := by decide

lemma games_against : ∀ g i j : Fin 3, i ≠ j → g ≠ i →
    (Better (top1 g) j i ∨ Better (top2 g) j i) := by decide

variable [LinearOrder F] [IsStrictOrderedRing F]

section lemmas

variable (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
  (ω : Fin N → Bool)
include hp hp1

lemma pathProb_pos (σ : Ord3) : 0 < pathProb p σ t ω := by
  rw [(pathProb_eq p σ t ω).2]; exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

lemma winProb_le (σ : Ord3) (i j : Fin 3) : winProb p σ i j ≤ p := by
  unfold winProb; split_ifs <;> linarith

lemma Cw_le (i j g : Fin 3) : Cw p t ω i j g ≤ p * postW p t ω g := by
  unfold Cw
  rw [sum_winner, postW_eq]
  have h1 := winProb_le p hp hp1 (top1 g) i j
  have h2 := winProb_le p hp hp1 (top2 g) i j
  have q1 := pathProb_pos p hp hp1 t ω (top1 g)
  have q2 := pathProb_pos p hp hp1 t ω (top2 g)
  nlinarith

lemma Cw_self (i j : Fin 3) (h : i ≠ j) : Cw p t ω i j i = p * postW p t ω i := by
  unfold Cw postW
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _
  by_cases hc : WinnerCorrect i σ
  · simp only [hc, ite_true]; rw [winProb_top p σ i j h hc]; ring
  · simp [hc]

lemma Cw_lt (i j g : Fin 3) (h : i ≠ j) (hg : g ≠ i) : Cw p t ω i j g < p * postW p t ω g := by
  unfold Cw
  rw [sum_winner, postW_eq]
  have h1 := winProb_le p hp hp1 (top1 g) i j
  have h2 := winProb_le p hp hp1 (top2 g) i j
  have q1 := pathProb_pos p hp hp1 t ω (top1 g)
  have q2 := pathProb_pos p hp hp1 t ω (top2 g)
  rcases games_against g i j h hg with hb | hb
  · have : winProb p (top1 g) i j = 1 - p := by
      unfold winProb; rw [if_neg]; intro hb'; exact absurd (hb.trans hb') (lt_irrefl _)
    rw [this]; nlinarith
  · have : winProb p (top2 g) i j = 1 - p := by
      unfold winProb; rw [if_neg]; intro hb'; exact absurd (hb.trans hb') (lt_irrefl _)
    rw [this]; nlinarith

lemma Cw_add (i j g : Fin 3) (h : i ≠ j) : Cw p t ω i j g + Cw p t ω j i g = postW p t ω g := by
  unfold Cw postW
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _
  by_cases hc : WinnerCorrect g σ
  · simp only [hc, ite_true]; rw [← mul_add, winProb_add p σ i j h, mul_one]
  · simp [hc]

lemma le_oneVal (i j g1 g2 : Fin 3) : extVal p t ω i j g1 g2 ≤ oneVal p t ω i j :=
  le_sup' (fun gg : Fin 3 × Fin 3 => extVal p t ω i j gg.1 gg.2) (mem_univ (g1, g2))

lemma postW_le_Wmax (y : Fin 3) : postW p t ω y ≤ Wmax p t ω := by
  unfold Wmax; fin_cases y <;> simp

lemma pair_le_M2 (y z : Fin 3) (h : y ≠ z) : postW p t ω y + postW p t ω z ≤ M2 p t ω := by
  unfold M2
  fin_cases y <;> fin_cases z
  all_goals first
    | exact absurd rfl h
    | exact (le_max_left _ _).trans (le_max_left _ _)
    | exact (le_max_right _ _).trans (le_max_left _ _)
    | exact le_max_right _ _
    | (rw [add_comm]; first
        | exact (le_max_left _ _).trans (le_max_left _ _)
        | exact (le_max_right _ _).trans (le_max_left _ _)
        | exact le_max_right _ _)

lemma Wmax_attained : ∃ y, postW p t ω y = Wmax p t ω := by
  unfold Wmax
  rcases le_total (postW p t ω 0) (postW p t ω 1) with h | h <;>
  rcases le_total (max (postW p t ω 0) (postW p t ω 1)) (postW p t ω 2) with h' | h'
  · exact ⟨2, (max_eq_right h').symm⟩
  · exact ⟨1, by rw [max_eq_left h', max_eq_right h]⟩
  · exact ⟨2, (max_eq_right h').symm⟩
  · exact ⟨0, by rw [max_eq_left h', max_eq_left h]⟩

lemma M2_attained : ∃ y z, y ≠ z ∧ postW p t ω y + postW p t ω z = M2 p t ω := by
  unfold M2
  rcases le_total (postW p t ω 0 + postW p t ω 1) (postW p t ω 0 + postW p t ω 2) with h | h <;>
  rcases le_total (max (postW p t ω 0 + postW p t ω 1) (postW p t ω 0 + postW p t ω 2))
    (postW p t ω 1 + postW p t ω 2) with h' | h'
  · exact ⟨1, 2, by decide, (max_eq_right h').symm⟩
  · exact ⟨0, 2, by decide, by rw [max_eq_left h', max_eq_right h]⟩
  · exact ⟨1, 2, by decide, (max_eq_right h').symm⟩
  · exact ⟨0, 1, by decide, by rw [max_eq_left h', max_eq_left h]⟩

/-- every candidate value is at most `max(Wmax, p·M2)`; mixed guesses other than `(i, j)` are
strictly below `p·M2` -/
lemma extVal_bound (i j g1 g2 : Fin 3) (h : i ≠ j) :
    (g1 = g2 → extVal p t ω i j g1 g2 = postW p t ω g1) ∧
    (g1 ≠ g2 → (g1, g2) ≠ (i, j) → extVal p t ω i j g1 g2 < p * M2 p t ω) ∧
    extVal p t ω i j i j = p * (postW p t ω i + postW p t ω j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rw [extVal_eq]; exact Cw_add p hp hp1 t ω i j g1 h
  · intro hne hij
    rw [extVal_eq]
    have hM := pair_le_M2 p hp hp1 t ω g1 g2 hne
    by_cases h1 : g1 = i
    · have h2 : g2 ≠ j := by intro e; exact hij (by rw [h1, e])
      have a1 := Cw_le p hp hp1 t ω i j g1
      have a2 := Cw_lt p hp hp1 t ω j i g2 (Ne.symm h) h2
      nlinarith
    · have a1 := Cw_lt p hp hp1 t ω i j g1 h h1
      have a2 := Cw_le p hp hp1 t ω j i g2
      nlinarith
  · rw [extVal_eq, Cw_self p hp hp1 t ω i j h, Cw_self p hp hp1 t ω j i (Ne.symm h)]; ring

end lemmas

/-- **Theorem 2 (K = 3 winner, one game left).** For every `p ∈ (1/2, 1)`, at every leaf of every
strategy, the game `{i, j}` is an optimal last game iff `p·M2 ≤ Wmax` (then all games are optimal,
value `Wmax`) or `W_i + W_j = M2` (value `p·M2`). -/
theorem w3_oneGame (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (i j : Fin 3) (h : i ≠ j) :
    IsOptGame p t ω i j ↔ (p * M2 p t ω ≤ Wmax p t ω ∨ postW p t ω i + postW p t ω j = M2 p t ω) := by
  -- the value of every game is at least `Wmax` and the game `(i, j)` is worth at least `p (W_i+W_j)`
  have lowW : ∀ i' j', i' ≠ j' → Wmax p t ω ≤ oneVal p t ω i' j' := by
    intro i' j' h'
    obtain ⟨y, hy⟩ := Wmax_attained p hp hp1 t ω
    rw [← hy, ← (extVal_bound p hp hp1 t ω i' j' y y h').1 rfl]
    exact le_oneVal p hp hp1 t ω i' j' y y
  have upper : ∀ i' j', i' ≠ j' → oneVal p t ω i' j' ≤ max (Wmax p t ω) (p * M2 p t ω) := by
    intro i' j' h'
    unfold oneVal
    refine sup'_le _ _ (fun gg _ => ?_)
    obtain ⟨g1, g2⟩ := gg
    obtain ⟨b1, b2, b3⟩ := extVal_bound p hp hp1 t ω i' j' g1 g2 h'
    by_cases e : g1 = g2
    · rw [b1 e]; exact (postW_le_Wmax p hp hp1 t ω g1).trans (le_max_left _ _)
    · by_cases e2 : (g1, g2) = (i', j')
      · simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
        rw [b3]
        exact (mul_le_mul_of_nonneg_left (pair_le_M2 p hp hp1 t ω _ _ h') (by linarith)).trans
          (le_max_right _ _)
      · exact (b2 e e2).le.trans (le_max_right _ _)
  constructor
  · intro hopt
    by_contra hc
    push_neg at hc
    obtain ⟨hlt, hne⟩ := hc
    have hlt2 : postW p t ω i + postW p t ω j < M2 p t ω :=
      lt_of_le_of_ne (pair_le_M2 p hp hp1 t ω i j h) hne
    -- the value of (i, j) is strictly below p·M2
    have hv : oneVal p t ω i j < p * M2 p t ω := by
      unfold oneVal
      rw [sup'_lt_iff]
      intro gg _
      obtain ⟨g1, g2⟩ := gg
      obtain ⟨b1, b2, b3⟩ := extVal_bound p hp hp1 t ω i j g1 g2 h
      by_cases e : g1 = g2
      · rw [b1 e]; exact (postW_le_Wmax p hp hp1 t ω g1).trans_lt hlt
      · by_cases e2 : (g1, g2) = (i, j)
        · simp only [Prod.mk.injEq] at e2; obtain ⟨rfl, rfl⟩ := e2
          rw [b3]; exact mul_lt_mul_of_pos_left hlt2 (by linarith)
        · exact b2 e e2
    obtain ⟨a, b, hab, habM⟩ := M2_attained p hp hp1 t ω
    have hab_val : p * M2 p t ω ≤ oneVal p t ω a b := by
      rw [← habM, ← (extVal_bound p hp hp1 t ω a b a b hab).2.2]
      exact le_oneVal p hp hp1 t ω a b a b
    have := hopt a b hab
    linarith
  · intro hc i' j' h'
    rcases hc with hc | hc
    · exact (upper i' j' h').trans (by rw [max_eq_left hc]; exact lowW i j h)
    · refine (upper i' j' h').trans (max_le (lowW i j h) ?_)
      rw [← hc, ← (extVal_bound p hp hp1 t ω i j i j h).2.2]
      exact le_oneVal p hp hp1 t ω i j i j

/-! ### Theorem 8(b): the optimal last games do not depend on `p ≥ 2/3` -/

lemma pairsum_iff (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (i j : Fin 3) (h : i ≠ j) :
    postW p t ω i + postW p t ω j = M2 p t ω ↔ ∀ y, postW p t ω (third i j) ≤ postW p t ω y := by
  obtain ⟨k1, k2, call⟩ := third_spec i j h
  set k := third i j
  constructor
  · intro hm y
    rcases call y with rfl | rfl | rfl
    · have := pair_le_M2 p hp hp1 t ω j k (Ne.symm k2); linarith
    · have := pair_le_M2 p hp hp1 t ω i k (Ne.symm k1); linarith
    · exact le_rfl
  · intro hy
    apply le_antisymm (pair_le_M2 p hp hp1 t ω i j h)
    obtain ⟨y, z, hyz, hM⟩ := M2_attained p hp hp1 t ω
    rw [← hM]
    have hi := hy i; have hj := hy j
    rcases call y with rfl | rfl | rfl <;> rcases call z with rfl | rfl | rfl
    all_goals first | exact absurd rfl hyz | linarith

/-- `p·M2 ≤ Wmax` iff `p·W_b ≤ q·W_a` for (every choice of) the leader `a` and runner-up `b` -/
lemma pM2_iff (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) :
    p * M2 p t ω ≤ Wmax p t ω ↔ ∀ a b : Fin 3, a ≠ b → (∀ y, postW p t ω y ≤ postW p t ω a) →
      (∀ y, y ≠ a → postW p t ω y ≤ postW p t ω b) → p * postW p t ω b ≤ (1 - p) * postW p t ω a := by
  constructor
  · intro hM a b hab ha hb
    have h1 := pair_le_M2 p hp hp1 t ω a b hab
    obtain ⟨y, hy⟩ := Wmax_attained p hp hp1 t ω
    have h2 : Wmax p t ω ≤ postW p t ω a := by rw [← hy]; exact ha y
    nlinarith
  · intro H
    obtain ⟨a, ha⟩ := Wmax_attained p hp hp1 t ω
    have haM : ∀ y, postW p t ω y ≤ postW p t ω a := fun y => ha ▸ postW_le_Wmax p hp hp1 t ω y
    -- the runner-up
    obtain ⟨b0, hb0⟩ : ∃ b0 : Fin 3, b0 ≠ a := ⟨if a = 0 then 1 else 0, by fin_cases a <;> decide⟩
    obtain ⟨c1, c2, call⟩ := third_spec a b0 (Ne.symm hb0)
    set c0 := third a b0
    let b := if postW p t ω c0 ≤ postW p t ω b0 then b0 else c0
    have hba : b ≠ a := by simp only [b]; split_ifs <;> assumption
    have hbM : ∀ y, y ≠ a → postW p t ω y ≤ postW p t ω b := by
      intro y hy
      rcases call y with rfl | rfl | rfl
      · exact absurd rfl hy
      · simp only [b]; split_ifs with hc
        · exact le_rfl
        · push_neg at hc; exact hc.le
      · simp only [b]; split_ifs with hc
        · exact hc
        · exact le_rfl
    have key := H a b (Ne.symm hba) haM hbM
    obtain ⟨y, z, hyz, hM⟩ := M2_attained p hp hp1 t ω
    have hsum : postW p t ω y + postW p t ω z ≤ postW p t ω a + postW p t ω b := by
      by_cases hy : y = a
      · subst hy; have := hbM z (Ne.symm hyz); linarith
      · by_cases hz : z = a
        · subst hz; have := hbM y hy; linarith
        · have := hbM y hy; have := haM z; have := hbM z hz
          have := haM y; nlinarith
    rw [← hM, ← ha]
    nlinarith

lemma postW_le_iff (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (y z : Fin 3) :
    postW p t ω y ≤ postW p t ω z ↔ ¬ lexLt (keyU t ω y) (keyU t ω z) := by
  rw [← w3_postW_lt_iff p hp hp1 t ω y z, not_lt]

/-- `(u₁, u₂) ↦ (u₁ + 1, u₂ + 1)` -/
def shift1 (k : ℕ × ℕ) : ℕ × ℕ := (k.1 + 1, k.2 + 1)

lemma pq_le_iff (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (a b : Fin 3) :
    p * postW p t ω b ≤ (1 - p) * postW p t ω a ↔ ¬ lexLt (keyU t ω b) (shift1 (keyU t ω a)) := by
  rw [← not_lt, not_iff_not, postW_fW, postW_fW]
  obtain ⟨b1, -⟩ := pathProb_eq p (top1 b) t ω
  obtain ⟨b2, -⟩ := pathProb_eq p (top2 b) t ω
  obtain ⟨a1, -⟩ := pathProb_eq p (top1 a) t ω
  obtain ⟨a2, -⟩ := pathProb_eq p (top2 a) t ω
  unfold keyU shift1
  set u1 := t.upsets (top1 b) ω
  set u2 := t.upsets (top2 b) ω
  set v1 := t.upsets (top1 a) ω
  set v2 := t.upsets (top2 a) ω
  have ep : ∀ u, u ≤ N → p * fW p N u = fW p (N + 1) u := by
    intro u hu; unfold fW; rw [show N + 1 - u = (N - u) + 1 by omega, pow_succ]; ring
  have eq : ∀ v, v ≤ N → (1 - p) * fW p N v = fW p (N + 1) (v + 1) := by
    intro v hv; unfold fW; rw [show N + 1 - (v + 1) = N - v by omega, pow_succ]; ring
  rw [mul_add, mul_add, ep u1 b1, ep u2 b2, eq v1 a1, eq v2 a2]
  have hb : fW p (N + 1) u1 + fW p (N + 1) u2 =
      fW p (N + 1) (min u1 u2) + fW p (N + 1) (max u1 u2) := by
    rcases le_total u1 u2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have ha : fW p (N + 1) (v1 + 1) + fW p (N + 1) (v2 + 1) =
      fW p (N + 1) (min v1 v2 + 1) + fW p (N + 1) (max v1 v2 + 1) := by
    rcases le_total v1 v2 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  rw [hb, ha]
  unfold fW
  exact sum2_lt_iff p hp hp1 (N + 1) _ _ _ _ min_le_max (by omega) (by omega) (by omega)

/-- the p-free characterization of the optimal last games -/
def OptGameKey {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j : Fin 3) : Prop :=
  (∀ a b : Fin 3, a ≠ b → (∀ y, ¬ lexLt (keyU t ω y) (keyU t ω a)) →
      (∀ y, y ≠ a → ¬ lexLt (keyU t ω y) (keyU t ω b)) →
      ¬ lexLt (keyU t ω b) (shift1 (keyU t ω a))) ∨
  (∀ y, ¬ lexLt (keyU t ω (third i j)) (keyU t ω y))

theorem w3_optGame_key (p : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) {α : Type} {N : ℕ}
    (t : Strategy 3 α N) (ω : Fin N → Bool) (i j : Fin 3) (h : i ≠ j) :
    IsOptGame p t ω i j ↔ OptGameKey t ω i j := by
  have hp' : 1 / 2 < p := by linarith
  rw [w3_oneGame p hp' hp1 t ω i j h, pM2_iff p hp' hp1 t ω, pairsum_iff p hp' hp1 t ω i j h]
  unfold OptGameKey
  apply or_congr
  · apply forall_congr'; intro a; apply forall_congr'; intro b; apply imp_congr_right; intro _
    apply imp_congr (forall_congr' fun y => postW_le_iff p hp hp1 t ω y a)
    apply imp_congr (forall_congr' fun y => imp_congr_right fun _ => postW_le_iff p hp hp1 t ω y b)
    exact pq_le_iff p hp hp1 t ω a b
  · exact forall_congr' fun y => postW_le_iff p hp hp1 t ω (third i j) y

/-- **Theorem 8(b) (K = 3 winner).** With one game left, the set of optimal games at every leaf of
every strategy is the same for all `p ∈ [2/3, 1)`. -/
theorem w3_lastGame_indep (p p' : F) (hp : 2 / 3 ≤ p) (hp1 : p < 1) (hp' : 2 / 3 ≤ p')
    (hp1' : p' < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j : Fin 3)
    (h : i ≠ j) : IsOptGame p t ω i j ↔ IsOptGame p' t ω i j := by
  rw [w3_optGame_key p hp hp1 t ω i j h, w3_optGame_key p' hp' hp1' t ω i j h]

end MM33K3
