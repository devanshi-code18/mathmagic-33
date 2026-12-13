import MM33LD.W3
import MM33LD.Liar

/-!
# K = 3 winner: every extra game strictly helps (T2 Theorem 7)

`P*_W(3, N+1) > P*_W(3, N)` for every `N` and every `p ∈ (1/2, 1)`.

Proof (T2): the set `SW` of states whose three duels, oriented along one of the two 3-cycles,
have margins in `{k, k+1}` (`k ≥ 0`) contains the start and, at every game, one of the two results
keeps the state in `SW` (`SW_step`). So every strategy has a path ending in `SW`
(`exists_SW_path`). At such a leaf there are players `a ≠ b` with `a` a leader and
`q·W_a < p·W_b` (`SW_leaf`, a statement about upset counts). Appending the game `a–b` there (guess
the winner), and a harmless game elsewhere, strictly improves any optimal `N`-game strategy.
-/

namespace MM33K3

open Finset NoisyTournament

/-! ### the near-balanced cycle states -/

/-- near-balanced cycle: oriented margins `x₁, x₂, x₃` all `≥ 0` and pairwise within 1 -/
def SD (x1 x2 x3 : ℤ) : Prop :=
  (0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ x3 ∧ x1 ≤ x2 + 1 ∧ x2 ≤ x1 + 1 ∧ x1 ≤ x3 + 1 ∧ x3 ≤ x1 + 1 ∧
    x2 ≤ x3 + 1 ∧ x3 ≤ x2 + 1) ∨
  (0 ≤ -x1 ∧ 0 ≤ -x2 ∧ 0 ≤ -x3 ∧ -x1 ≤ -x2 + 1 ∧ -x2 ≤ -x1 + 1 ∧ -x1 ≤ -x3 + 1 ∧
    -x3 ≤ -x1 + 1 ∧ -x2 ≤ -x3 + 1 ∧ -x3 ≤ -x2 + 1)

/-- the state of net wins `(d_AB, d_AC, d_BC)` is a near-balanced cycle (margins
`d_AB, d_BC, d_CA` along `A > B > C > A`, or all reversed) -/
def SW (w : V3) : Prop := ∃ d1 d2 d3 : ℤ, W d1 d2 d3 = w ∧ SD d1 d3 (-d2)

lemma res_vals : res 0 1 = ⟨1, 1, -1⟩ ∧ res 1 0 = ⟨-1, -1, 1⟩ ∧ res 0 2 = ⟨1, 1, 1⟩ ∧
    res 2 0 = ⟨-1, -1, -1⟩ ∧ res 1 2 = ⟨1, -1, 1⟩ ∧ res 2 1 = ⟨-1, 1, -1⟩ := by decide

lemma SW_zero : SW 0 := ⟨0, 0, 0, by simp [W]; rfl, Or.inl (by norm_num)⟩

lemma W_add (a b c a' b' c' : ℤ) : W a b c + W a' b' c' = W (a + a') (b + b') (c + c') := by
  ext <;> simp [W] <;> ring

/-- one of the two results of every game keeps the state near-balanced -/
theorem SW_step (w : V3) (hs : SW w) (i j : Fin 3) (h : i ≠ j) :
    SW (w + res i j) ∨ SW (w + res j i) := by
  obtain ⟨d1, d2, d3, rfl, hd⟩ := hs
  obtain ⟨r01, r10, r02, r20, r12, r21⟩ := res_W
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r01, r10, r02, r20, r12, r21, W_add]
  -- (0,1): A–B moves d1
  · by_cases hc : (d1 ≤ d3 ∧ d1 ≤ -d2 ∧ 0 ≤ d1) ∨ (-d1 ≤ -d3 ∧ -d1 ≤ d2 ∧ 0 ≤ -d1)
    · rcases hc with hc | hc
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
  -- (0,2): A–C moves d2 (x3 = -d2)
  · by_cases hc : (-d2 ≤ d1 ∧ -d2 ≤ d3 ∧ 0 ≤ -d2) ∨ (d2 ≤ -d1 ∧ d2 ≤ -d3 ∧ 0 ≤ d2)
    · rcases hc with hc | hc
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
  -- (1,0)
  · by_cases hc : (d1 ≤ d3 ∧ d1 ≤ -d2 ∧ 0 ≤ d1) ∨ (-d1 ≤ -d3 ∧ -d1 ≤ d2 ∧ 0 ≤ -d1)
    · rcases hc with hc | hc
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
  -- (1,2): B–C moves d3
  · by_cases hc : (d3 ≤ d1 ∧ d3 ≤ -d2 ∧ 0 ≤ d3) ∨ (-d3 ≤ -d1 ∧ -d3 ≤ d2 ∧ 0 ≤ -d3)
    · rcases hc with hc | hc
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
  -- (2,0)
  · by_cases hc : (-d2 ≤ d1 ∧ -d2 ≤ d3 ∧ 0 ≤ -d2) ∨ (d2 ≤ -d1 ∧ d2 ≤ -d3 ∧ 0 ≤ d2)
    · rcases hc with hc | hc
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
  -- (2,1)
  · by_cases hc : (d3 ≤ d1 ∧ d3 ≤ -d2 ∧ 0 ≤ d3) ∨ (-d3 ≤ -d1 ∧ -d3 ≤ d2 ∧ 0 ≤ -d3)
    · rcases hc with hc | hc
      · right; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
      · left; exact ⟨_, _, _, rfl, by unfold SD at *; omega⟩
    · rcases hd with hd | hd
      · left; exact ⟨_, _, _, rfl, by unfold SD; omega⟩
      · right; exact ⟨_, _, _, rfl, by unfold SD; omega⟩

theorem exists_SW_path {α : Type} : ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3), Par w → SW w →
    ∃ ω, SW (finalW w t ω) := by
  intro n t
  induction t with
  | leaf g => intro w _ hs; exact ⟨Fin.elim0, by simpa [finalW] using hs⟩
  | @game n i j h a b iha ihb =>
    intro w hw hs
    rcases SW_step w hs i j h with h1 | h1
    · obtain ⟨ω, hω⟩ := iha _ (par_add_res hw i j h) h1
      exact ⟨Fin.cons true ω, by rw [finalW_cons_true]; exact hω⟩
    · obtain ⟨ω, hω⟩ := ihb _ (par_add_res hw j i (Ne.symm h)) h1
      exact ⟨Fin.cons false ω, by rw [finalW_cons_false]; exact hω⟩

/-! ### the leaf condition, as a statement about upset counts -/

/-- `P` is dominated by `Q` (under some matching of the two orders) -/
def le2 (P Q : ℕ × ℕ) : Prop := (P.1 ≤ Q.1 ∧ P.2 ≤ Q.2) ∨ (P.1 ≤ Q.2 ∧ P.2 ≤ Q.1)

/-- `Pb` is within one upset of `Pa` in both orders, and not worse in one of them -/
def near2 (Pb Pa : ℕ × ℕ) : Prop :=
  (Pb.1 ≤ Pa.1 + 1 ∧ Pb.2 ≤ Pa.2 + 1 ∧ (Pb.1 ≤ Pa.1 ∨ Pb.2 ≤ Pa.2)) ∨
  (Pb.1 ≤ Pa.2 + 1 ∧ Pb.2 ≤ Pa.1 + 1 ∧ (Pb.1 ≤ Pa.2 ∨ Pb.2 ≤ Pa.1))

/-- the "good leaf" condition on the six upset counts `uo1 … ur3` (`P_A = (uo1, uo2)`,
`P_B = (uo3, ur2)`, `P_C = (ur1, ur3)`), spelled out over the six ordered pairs `(a, b)` -/
def GoodU (uo1 uo2 uo3 ur1 ur2 ur3 : ℕ) : Prop :=
  -- a = A
  (le2 (uo1, uo2) (uo3, ur2) ∧ le2 (uo1, uo2) (ur1, ur3) ∧
    (near2 (uo3, ur2) (uo1, uo2) ∨ near2 (ur1, ur3) (uo1, uo2))) ∨
  -- a = B
  (le2 (uo3, ur2) (uo1, uo2) ∧ le2 (uo3, ur2) (ur1, ur3) ∧
    (near2 (uo1, uo2) (uo3, ur2) ∨ near2 (ur1, ur3) (uo3, ur2))) ∨
  -- a = C
  (le2 (ur1, ur3) (uo1, uo2) ∧ le2 (ur1, ur3) (uo3, ur2) ∧
    (near2 (uo1, uo2) (ur1, ur3) ∨ near2 (uo3, ur2) (ur1, ur3)))

theorem SW_leaf (w : V3) (hs : SW w) (N uo1 uo2 uo3 ur1 ur2 ur3 : ℕ)
    (h1 : w.a = N - 2 * (uo1 : ℤ)) (h2 : w.b = N - 2 * (uo2 : ℤ)) (h3 : w.c = N - 2 * (uo3 : ℤ))
    (h4 : -w.a = N - 2 * (ur1 : ℤ)) (h5 : -w.b = N - 2 * (ur2 : ℤ))
    (h6 : -w.c = N - 2 * (ur3 : ℤ)) :
    GoodU uo1 uo2 uo3 ur1 ur2 ur3 := by
  obtain ⟨d1, d2, d3, rfl, hd⟩ := hs
  simp only [W] at h1 h2 h3 h4 h5 h6
  unfold SD at hd
  unfold GoodU le2 near2
  simp only
  rcases hd with hd | hd <;>
  rcases (by omega : d1 = d3 ∨ d1 = d3 + 1 ∨ d3 = d1 + 1) with e1 | e1 | e1 <;>
  rcases (by omega : d1 = -d2 ∨ d1 = -d2 + 1 ∨ -d2 = d1 + 1) with e2 | e2 | e2 <;>
  first
    | (exfalso; omega)
    | (left; omega)
    | (right; left; omega)
    | (right; right; omega)

/-! ### analytic part -/

section analytic

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- `f u = p^(N-u) q^u` -/
def fW (p : F) (N u : ℕ) : F := p ^ (N - u) * (1 - p) ^ u

lemma fW_pos (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N u : ℕ) : 0 < fW p N u :=
  mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

lemma fW_succ (p : F) (N u : ℕ) (h : u + 1 ≤ N) : p * fW p N (u + 1) = (1 - p) * fW p N u := by
  unfold fW
  rw [show N - u = (N - (u + 1)) + 1 by omega, pow_succ, pow_succ]; ring

lemma fW_anti (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N u : ℕ) :
    ∀ k : ℕ, u + k ≤ N → fW p N (u + k) ≤ fW p N u := by
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro h
    have e := fW_succ p N (u + k) (by omega)
    have h1 := ih (by omega)
    have h2 := fW_pos p hp hp1 N (u + k)
    have h3 : fW p N (u + (k + 1)) ≤ fW p N (u + k) := by
      rw [show u + (k + 1) = u + k + 1 by ring]
      by_contra hc; push_neg at hc
      have : p * fW p N (u + k) < p * fW p N (u + k + 1) := mul_lt_mul_of_pos_left hc (by linarith)
      nlinarith
    exact h3.trans h1

lemma fW_le (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N u v : ℕ) (huv : u ≤ v) (hv : v ≤ N) :
    fW p N v ≤ fW p N u := by
  have := fW_anti p hp hp1 N u (v - u) (by omega)
  rwa [show u + (v - u) = v by omega] at this

lemma q_le_p (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N u u' : ℕ) (h : u' ≤ u + 1) (hu : u ≤ N)
    (hu' : u' ≤ N) : (1 - p) * fW p N u ≤ p * fW p N u' := by
  rcases Nat.lt_or_ge u u' with h1 | h1
  · rw [show u' = u + 1 by omega, fW_succ p N u (by omega)]
  · have := fW_le p hp hp1 N u' u h1 hu
    have := fW_pos p hp hp1 N u
    nlinarith

lemma q_lt_p (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N u u' : ℕ) (h : u' ≤ u) (hu : u ≤ N) :
    (1 - p) * fW p N u < p * fW p N u' := by
  have := fW_le p hp hp1 N u' u h hu
  have := fW_pos p hp hp1 N u
  nlinarith

lemma postW_fW (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (y : Fin 3) :
    postW p t ω y = fW p N (t.upsets (top1 y) ω) + fW p N (t.upsets (top2 y) ω) := by
  rw [postW_eq, (pathProb_eq p _ t ω).2, (pathProb_eq p _ t ω).2]; rfl

lemma le2_postW (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (a y : Fin 3)
    (h : le2 (t.upsets (top1 a) ω, t.upsets (top2 a) ω) (t.upsets (top1 y) ω, t.upsets (top2 y) ω)) :
    postW p t ω y ≤ postW p t ω a := by
  rw [postW_fW, postW_fW]
  have b1 := (pathProb_eq p (top1 y) t ω).1
  have b2 := (pathProb_eq p (top2 y) t ω).1
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2
  · exact add_le_add (fW_le p hp hp1 N _ _ h1 b1) (fW_le p hp hp1 N _ _ h2 b2)
  · rw [add_comm (fW p N (t.upsets (top1 y) ω))]
    exact add_le_add (fW_le p hp hp1 N _ _ h1 b2) (fW_le p hp hp1 N _ _ h2 b1)

lemma near2_postW (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (a b : Fin 3)
    (h : near2 (t.upsets (top1 b) ω, t.upsets (top2 b) ω) (t.upsets (top1 a) ω, t.upsets (top2 a) ω)) :
    (1 - p) * postW p t ω a < p * postW p t ω b := by
  rw [postW_fW, postW_fW]
  have a1 := (pathProb_eq p (top1 a) t ω).1
  have a2 := (pathProb_eq p (top2 a) t ω).1
  have b1 := (pathProb_eq p (top1 b) t ω).1
  have b2 := (pathProb_eq p (top2 b) t ω).1
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp only at h1 h2 h3
  · have l1 := q_le_p p hp hp1 N _ _ h1 a1 b1
    have l2 := q_le_p p hp hp1 N _ _ h2 a2 b2
    rcases h3 with h3 | h3
    · have := q_lt_p p hp hp1 N _ _ h3 a1; linarith
    · have := q_lt_p p hp hp1 N _ _ h3 a2; linarith
  · have l1 := q_le_p p hp hp1 N _ _ h1 a2 b1
    have l2 := q_le_p p hp hp1 N _ _ h2 a1 b2
    rcases h3 with h3 | h3
    · have := q_lt_p p hp hp1 N _ _ h3 a2; linarith
    · have := q_lt_p p hp hp1 N _ _ h3 a1; linarith

/-- at a near-balanced leaf: a leader `a` and another player `b` with `q·W_a < p·W_b` -/
theorem good_leaf (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) {α : Type} {N : ℕ} (t : Strategy 3 α N)
    (ω : Fin N → Bool) (hs : SW (finalW 0 t ω)) :
    ∃ a b : Fin 3, a ≠ b ∧ (∀ y, postW p t ω y ≤ postW p t ω a) ∧
      (1 - p) * postW p t ω a < p * postW p t ω b := by
  have hS : ∀ σ, Sv σ (finalW 0 t ω) = N - 2 * (t.upsets σ ω : ℤ) := by
    intro σ; rw [Sv_finalW, Sv_zero]; ring
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := Sv_o (finalW 0 t ω)
  have G := SW_leaf (finalW 0 t ω) hs N (t.upsets o1 ω) (t.upsets o2 ω) (t.upsets o3 ω)
    (t.upsets r1 ω) (t.upsets r2 ω) (t.upsets r3 ω)
    (by rw [← v1, hS]) (by rw [← v3, hS]) (by rw [← v5, hS])
    (by rw [← v2, hS]) (by rw [← v4, hS]) (by rw [← v6, hS])
  have ylist : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  unfold GoodU at G
  rcases G with ⟨l1, l2, n | n⟩ | ⟨l1, l2, n | n⟩ | ⟨l1, l2, n | n⟩
  · refine ⟨0, 1, by decide, ?_, near2_postW p hp hp1 t ω 0 1 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le_rfl
    · exact le2_postW p hp hp1 t ω 0 1 l1
    · exact le2_postW p hp hp1 t ω 0 2 l2
  · refine ⟨0, 2, by decide, ?_, near2_postW p hp hp1 t ω 0 2 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le_rfl
    · exact le2_postW p hp hp1 t ω 0 1 l1
    · exact le2_postW p hp hp1 t ω 0 2 l2
  · refine ⟨1, 0, by decide, ?_, near2_postW p hp hp1 t ω 1 0 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le2_postW p hp hp1 t ω 1 0 l1
    · exact le_rfl
    · exact le2_postW p hp hp1 t ω 1 2 l2
  · refine ⟨1, 2, by decide, ?_, near2_postW p hp hp1 t ω 1 2 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le2_postW p hp hp1 t ω 1 0 l1
    · exact le_rfl
    · exact le2_postW p hp hp1 t ω 1 2 l2
  · refine ⟨2, 0, by decide, ?_, near2_postW p hp hp1 t ω 2 0 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le2_postW p hp hp1 t ω 2 0 l1
    · exact le2_postW p hp hp1 t ω 2 1 l2
    · exact le_rfl
  · refine ⟨2, 1, by decide, ?_, near2_postW p hp hp1 t ω 2 1 n⟩
    intro y; rcases ylist y with rfl | rfl | rfl
    · exact le2_postW p hp hp1 t ω 2 0 l1
    · exact le2_postW p hp hp1 t ω 2 1 l2
    · exact le_rfl

lemma winProb_add (p : F) (σ : Ord3) (i j : Fin 3) (h : i ≠ j) :
    winProb p σ i j + winProb p σ j i = 1 := by
  have hne : σ i ≠ σ j := fun e => h (σ.injective e)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have b1 : Better σ i j := h1
    have b2 : ¬ Better σ j i := not_lt.2 h1.le
    simp only [winProb, b1, b2, ite_true, ite_false]; ring
  · have b1 : ¬ Better σ i j := not_lt.2 h1.le
    have b2 : Better σ j i := h1
    simp only [winProb, b1, b2, ite_true, ite_false]; ring

lemma winProb_top (p : F) (σ : Ord3) (a b : Fin 3) (h : a ≠ b) (hc : WinnerCorrect a σ) :
    winProb p σ a b = p := by
  have hne : σ a ≠ σ b := fun e => h (σ.injective e)
  have hb : Better σ a b := by
    unfold WinnerCorrect at hc
    show σ a < σ b
    rw [Fin.lt_def]
    have := Fin.val_ne_of_ne hne
    omega
  simp only [winProb, hb, ite_true]

/-- appending a game `{i, j}` and keeping the guess `i` changes nothing -/
lemma extVal_same (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j : Fin 3)
    (h : i ≠ j) : extVal p t ω i j i i = postW p t ω i := by
  unfold extVal postW
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hc : WinnerCorrect i σ
  · simp only [hc, ite_true]; rw [← mul_add, winProb_add p σ i j h, mul_one]
  · simp [hc]

/-- appending the game `a–b` with guess = winner gives `p·W_a + p·W_b` -/
lemma extVal_ab (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (a b : Fin 3)
    (h : a ≠ b) : extVal p t ω a b a b = p * postW p t ω a + p * postW p t ω b := by
  unfold extVal postW
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : WinnerCorrect a σ <;> by_cases hb : WinnerCorrect b σ <;>
    simp only [ha, hb, ite_true, ite_false, mul_zero, add_zero, zero_add]
  · rw [winProb_top p σ a b h ha, winProb_top p σ b a (Ne.symm h) hb]; ring
  · rw [winProb_top p σ a b h ha]; ring
  · rw [winProb_top p σ b a (Ne.symm h) hb]; ring

/-- **Theorem 7 (K = 3 winner).** For every `p ∈ (1/2, 1)` and every `N`: if `v` and `v'` are the
optimal winner success probabilities with `N` and `N + 1` games, then `v < v'`. -/
theorem w3_strictMono (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) (v v' : F)
    (hv : IsOptimalW p 3 N v) (hv' : IsOptimalW p 3 (N + 1) v') : v < v' := by
  obtain ⟨-, t, ht⟩ := hv
  obtain ⟨ω0, hω0⟩ := exists_SW_path t 0 par_zero SW_zero
  obtain ⟨a, b, hab, hlead, hgain⟩ := good_leaf p hp hp1 t ω0 hω0
  set g := t.leafGuess
  let oth : Fin 3 → Fin 3 := fun y => if y = 0 then 1 else 0
  have hoth : ∀ y, y ≠ oth y := by decide
  let G : (Fin N → Bool) → {e : Fin 3 × Fin 3 // e.1 ≠ e.2} := fun ω =>
    if ω = ω0 then ⟨(a, b), hab⟩ else ⟨(g ω, oth (g ω)), hoth _⟩
  let gN : (Fin (N + 1) → Bool) → Fin 3 := fun ω' =>
    if Fin.init ω' = ω0 then (if ω' (Fin.last N) then a else b) else g (Fin.init ω')
  have hval : successW p ((t.appendGame G).withGuess gN) =
      ((Nat.factorial 3 : ℕ) : F)⁻¹ * (∑ ω, postW p t ω (g ω) +
        (p * postW p t ω0 a + p * postW p t ω0 b - postW p t ω0 (g ω0))) := by
    rw [successW_append]
    congr 1
    have e : ∀ ω, extVal p t ω (G ω).1.1 (G ω).1.2 (gN (Fin.snoc ω true)) (gN (Fin.snoc ω false)) =
        postW p t ω (g ω) + (if ω = ω0 then (p * postW p t ω0 a + p * postW p t ω0 b -
          postW p t ω0 (g ω0)) else 0) := by
      intro ω
      by_cases h0 : ω = ω0
      · subst h0
        simp only [G, gN, Fin.init_snoc, Fin.snoc_last, ite_true, Bool.false_eq_true, ite_false]
        rw [extVal_ab p t _ a b hab]; ring
      · simp only [G, gN, Fin.init_snoc, h0, ite_false, add_zero]
        exact extVal_same p t ω _ _ (hoth _)
    rw [Finset.sum_congr rfl (fun ω _ => e ω), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hg : postW p t ω0 (g ω0) ≤ postW p t ω0 a := hlead _
  have hpos : (0 : F) < ((Nat.factorial 3 : ℕ) : F)⁻¹ := by positivity
  calc v = successW p t := ht.symm
    _ = ((Nat.factorial 3 : ℕ) : F)⁻¹ * ∑ ω, postW p t ω (g ω) := successW_eq p t
    _ < successW p ((t.appendGame G).withGuess gN) := by
        rw [hval]; apply mul_lt_mul_of_pos_left _ hpos; nlinarith
    _ ≤ v' := hv'.1 _

end analytic

end MM33K3
