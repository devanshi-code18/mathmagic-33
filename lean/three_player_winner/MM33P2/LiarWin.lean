import MM33P2.LiarKey
import MM33P2.Base

/-!
# P2(d), liar part: picking the best of 3 players against `e` lies needs exactly `3e + 2` games

`LiarPicks e t`: the leaf guess of `t` is the best player of `σ` on every path with at most `e`
games won by the worse player (`Strategy.upsets σ t ω ≤ e`), for every true order `σ`
(the winner analogue of the shared `LiarSorts`). `liarPickNumber K e` is the least such horizon.

* Upper bound (`ub`): keep a loss counter per player; a player with `≥ e + 1` losses is dead (every
  order with it on top has `≥ e + 1` upsets); while two players are alive play two alive players.
  The potential `Σ_y min(losses_y, e + 1)` grows by one per game and is `≤ 3e + 1` while two
  players live, so after `3e + 2` games at most one is alive, and it is the guess.
* Lower bound (adversary): `L_y = min` upsets over the orders with `y` on top
  (`= losses_y + min(n_zw, n_wz)`). Against any game, some answer keeps two players with
  `L ≤ e` and raises `Σ_y min(L_y, e + 1)` by at most one, as long as that sum is `≤ 3e`
  (`key_step`, `omega`). So after `3e + 1` games two players still have an order within `e` lies.
-/

namespace MM33P2

open Finset NoisyTournament MM33K3

/-! ## Definitions -/

/-- `t` picks the best player against at most `e` lies. -/
def LiarPicks {K : ℕ} (e : ℕ) {N : ℕ} (t : Strategy K (Fin K) N) : Prop :=
  ∀ (σ : Equiv.Perm (Fin K)) (ω : Fin N → Bool), t.upsets σ ω ≤ e →
    WinnerCorrect (t.leafGuess ω) σ

/-- some horizon-`N` strategy picks the best of `K` players against `e` lies -/
def LiarPickable (K e N : ℕ) : Prop := ∃ t : Strategy K (Fin K) N, LiarPicks e t

/-- least horizon that picks the best of `K` players against `e` lies -/
noncomputable def liarPickNumber (K e : ℕ) : ℕ := sInf {N | LiarPickable K e N}

/-! ## Upper bound: `3e + 2` games suffice -/

/-- loss counters of the three players -/
@[ext] structure Tri where
  a : ℕ
  b : ℕ
  c : ℕ

def Tri.get (t : Tri) : Fin 3 → ℕ
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c

def Tri.bump (t : Tri) : Fin 3 → Tri
  | 0 => ⟨t.a + 1, t.b, t.c⟩
  | 1 => ⟨t.a, t.b + 1, t.c⟩
  | 2 => ⟨t.a, t.b, t.c + 1⟩

/-- the game played: two alive players (losses `≤ e`) if there are two, else `A–B` -/
def choice (e : ℕ) (t : Tri) : Fin 3 × Fin 3 :=
  if t.a ≤ e ∧ t.b ≤ e then (0, 1) else if t.a ≤ e ∧ t.c ≤ e then (0, 2)
  else if t.b ≤ e ∧ t.c ≤ e then (1, 2) else (0, 1)

lemma choice_ne (e : ℕ) (t : Tri) : (choice e t).1 ≠ (choice e t).2 := by
  unfold choice; split_ifs <;> decide

/-- the guess: the first alive player -/
def pick (e : ℕ) (t : Tri) : Fin 3 := if t.a ≤ e then 0 else if t.b ≤ e then 1 else 2

/-- the loss-counting strategy with `n` games left from loss counters `t` -/
def ub (e : ℕ) : (n : ℕ) → Tri → Strategy 3 (Fin 3) n
  | 0, t => .leaf (pick e t)
  | n + 1, t => .game (choice e t).1 (choice e t).2 (choice_ne e t)
      (ub e n (t.bump (choice e t).2)) (ub e n (t.bump (choice e t).1))

/-- loss counters at the leaf of `ω` -/
def finT (e : ℕ) : (n : ℕ) → Tri → (Fin n → Bool) → Tri
  | 0, t, _ => t
  | n + 1, t, ω => if ω 0 then finT e n (t.bump (choice e t).2) (Fin.tail ω)
      else finT e n (t.bump (choice e t).1) (Fin.tail ω)

lemma leafGuess_ub (e : ℕ) : ∀ (n : ℕ) (t : Tri) (ω : Fin n → Bool),
    (ub e n t).leafGuess ω = pick e (finT e n t ω) := by
  intro n
  induction n with
  | zero => intro t ω; rfl
  | succ n ih =>
    intro t ω
    simp only [ub, finT, Strategy.leafGuess]
    split_ifs <;> rw [ih]

/-- the best player of `σ` -/
def topOf (σ : Ord3) : Fin 3 := σ.symm 0

lemma better_topOf (σ : Ord3) (j : Fin 3) (hj : j ≠ topOf σ) : Better σ (topOf σ) j := by
  unfold Better topOf
  simp only [Equiv.apply_symm_apply]
  have : σ j ≠ 0 := by
    intro h; apply hj; simp only [topOf]; rw [← h, Equiv.symm_apply_apply]
  exact Fin.pos_iff_ne_zero.2 this

lemma get_bump (t : Tri) (y z : Fin 3) : (t.bump y).get z = t.get z + if z = y then 1 else 0 := by
  fin_cases y <;> fin_cases z <;> rfl

/-- every loss of the best player is an upset -/
theorem finT_top_le (e : ℕ) (σ : Ord3) : ∀ (n : ℕ) (t : Tri) (ω : Fin n → Bool),
    (finT e n t ω).get (topOf σ) ≤ t.get (topOf σ) + (ub e n t).upsets σ ω := by
  intro n
  induction n with
  | zero => intro t ω; simp [finT, Strategy.upsets]
  | succ n ih =>
    intro t ω
    have hne := choice_ne e t
    by_cases h0 : ω 0 = true
    · simp only [finT, ub, Strategy.upsets, h0, ite_true]
      refine (ih _ _).trans ?_
      rw [get_bump]
      by_cases hj : (choice e t).2 = topOf σ
      · have hb : ¬ Better σ (choice e t).1 (choice e t).2 := by
          rw [← better_swap σ hne, hj]; exact better_topOf σ _ (hj ▸ hne)
        rw [if_pos hj.symm, if_neg hb]; omega
      · rw [if_neg (Ne.symm hj)]; split_ifs <;> omega
    · simp only [finT, ub, Strategy.upsets, h0, Bool.false_eq_true, ite_false]
      refine (ih _ _).trans ?_
      rw [get_bump]
      by_cases hj : (choice e t).1 = topOf σ
      · have hb : ¬ Better σ (choice e t).2 (choice e t).1 := by
          rw [← better_swap σ (Ne.symm hne), hj]; exact better_topOf σ _ (hj ▸ (Ne.symm hne))
        rw [if_pos hj.symm, if_neg hb]; omega
      · rw [if_neg (Ne.symm hj)]; split_ifs <;> omega

/-- number of alive players -/
def nAlive (e : ℕ) (t : Tri) : ℕ :=
  (if t.a ≤ e then 1 else 0) + (if t.b ≤ e then 1 else 0) + (if t.c ≤ e then 1 else 0)

/-- the potential `Σ_y min(losses_y, e + 1)` -/
def pot (e : ℕ) (t : Tri) : ℕ := min t.a (e + 1) + min t.b (e + 1) + min t.c (e + 1)

lemma nAlive_bump (e : ℕ) (t : Tri) (y : Fin 3) : nAlive e (t.bump y) ≤ nAlive e t := by
  fin_cases y <;> simp only [nAlive, Tri.bump] <;>
  by_cases h1 : t.a ≤ e <;> by_cases h2 : t.b ≤ e <;> by_cases h3 : t.c ≤ e <;>
  by_cases h4 : t.a + 1 ≤ e <;> by_cases h5 : t.b + 1 ≤ e <;> by_cases h6 : t.c + 1 ≤ e <;>
  simp only [h1, h2, h3, h4, h5, h6, if_true, if_false] <;> omega

lemma nAlive_finT (e : ℕ) : ∀ (n : ℕ) (t : Tri) (ω : Fin n → Bool),
    nAlive e (finT e n t ω) ≤ nAlive e t := by
  intro n
  induction n with
  | zero => intro t ω; rfl
  | succ n ih =>
    intro t ω
    simp only [finT]
    split_ifs
    · exact (ih _ _).trans (nAlive_bump _ _ _)
    · exact (ih _ _).trans (nAlive_bump _ _ _)

lemma pot_bump_choice (e : ℕ) (t : Tri) (h : 2 ≤ nAlive e t) :
    pot e (t.bump (choice e t).1) = pot e t + 1 ∧ pot e (t.bump (choice e t).2) = pot e t + 1 := by
  unfold nAlive at h
  unfold choice
  split_ifs at h <;> split_ifs <;> simp only [Tri.bump, pot] <;> constructor <;> omega

theorem pot_finT (e : ℕ) : ∀ (n : ℕ) (t : Tri) (ω : Fin n → Bool),
    nAlive e (finT e n t ω) ≤ 1 ∨ pot e (finT e n t ω) = pot e t + n := by
  intro n
  induction n with
  | zero => intro t ω; right; rfl
  | succ n ih =>
    intro t ω
    by_cases ha : nAlive e t ≤ 1
    · left; exact (nAlive_finT e _ _ _).trans ha
    · obtain ⟨h1, h2⟩ := pot_bump_choice e t (by omega)
      simp only [finT]
      split_ifs
      · rcases ih (t.bump (choice e t).2) (Fin.tail ω) with h | h
        · left; exact h
        · right; rw [h, h2]; ring
      · rcases ih (t.bump (choice e t).1) (Fin.tail ω) with h | h
        · left; exact h
        · right; rw [h, h1]; ring

lemma pot_le (e : ℕ) (t : Tri) (h : 2 ≤ nAlive e t) : pot e t ≤ 3 * e + 1 := by
  unfold nAlive at h; unfold pot; split_ifs at h <;> omega

lemma pick_eq (e : ℕ) (t : Tri) (h : nAlive e t ≤ 1) (y : Fin 3) (hy : t.get y ≤ e) :
    pick e t = y := by
  unfold nAlive at h
  unfold pick
  fin_cases y <;> simp only [Tri.get] at hy <;> split_ifs at h ⊢ <;> first | rfl | omega

lemma winnerCorrect_topOf (σ : Ord3) : WinnerCorrect (topOf σ) σ := by
  simp [WinnerCorrect, topOf]

/-- **Upper bound.** For `N ≥ 3e + 2` the loss-counting strategy picks the best of three
against `e` lies. -/
theorem ub_picks (e N : ℕ) (hN : 3 * e + 2 ≤ N) : LiarPicks e (ub e N ⟨0, 0, 0⟩) := by
  intro σ ω hu
  rw [leafGuess_ub]
  have h1 := finT_top_le e σ N ⟨0, 0, 0⟩ ω
  have h0 : (⟨0, 0, 0⟩ : Tri).get (topOf σ) = 0 := by fin_cases σ <;> rfl
  have htop : (finT e N ⟨0, 0, 0⟩ ω).get (topOf σ) ≤ e := by omega
  have hal : nAlive e (finT e N ⟨0, 0, 0⟩ ω) ≤ 1 := by
    rcases pot_finT e N ⟨0, 0, 0⟩ ω with h | h
    · exact h
    · by_contra hc
      have := pot_le e (finT e N ⟨0, 0, 0⟩ ω) (by omega)
      have h0' : pot e ⟨0, 0, 0⟩ = 0 := by simp [pot]
      omega
  rw [pick_eq e _ hal _ htop]
  exact winnerCorrect_topOf σ

/-! ## Lower bound: `3e + 1` games do not suffice -/

theorem exists_open_path (e : ℕ) {α : Type} : ∀ {n : ℕ} (t : Strategy 3 α n) (w : Wins 3),
    Open e w → capL e w + n ≤ 3 * e + 1 → ∃ ω, Open e (finWins t w ω) := by
  intro n t
  induction t with
  | leaf g => intro w ho _; exact ⟨Fin.elim0, ho⟩
  | @game n i j h a b iha ihb =>
    intro w ho hc
    rcases key_step e w ho (by omega) i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨ω, hω⟩ := iha (addWin w i j) h1 (by omega)
      exact ⟨Fin.cons true ω, by simpa [finWins] using hω⟩
    · obtain ⟨ω, hω⟩ := ihb (addWin w j i) h1 (by omega)
      exact ⟨Fin.cons false ω, by simpa [finWins] using hω⟩

lemma exists_order_L (w : Wins 3) (y : Fin 3) : ∃ σ : Ord3, WinnerCorrect y σ ∧ ups σ w = Lw w y := by
  have e1 : ∀ a b : Fin 3, Better o1 b a ↔ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
    decide
  have e2 : ∀ a b : Fin 3, Better o2 b a ↔ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) := by
    decide
  have e3 : ∀ a b : Fin 3, Better o3 b a ↔ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by
    decide
  have e4 : ∀ a b : Fin 3, Better r2 b a ↔ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by
    decide
  have e5 : ∀ a b : Fin 3, Better r1 b a ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 1) := by
    decide
  have e6 : ∀ a b : Fin 3, Better r3 b a ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 0) := by
    decide
  fin_cases y
  · by_cases h : w 2 1 ≤ w 1 2
    · refine ⟨o1, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e1]; simp [Lw]; omega
    · refine ⟨o2, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e2]; simp [Lw]; omega
  · by_cases h : w 2 0 ≤ w 0 2
    · refine ⟨o3, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e3]; simp [Lw]; omega
    · refine ⟨r2, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e4]; simp [Lw]; omega
  · by_cases h : w 0 1 ≤ w 1 0
    · refine ⟨r1, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e5]; simp [Lw]; omega
    · refine ⟨r3, by decide, ?_⟩
      simp only [ups, Fin.sum_univ_three, e6]; simp [Lw]; omega

/-- **Lower bound.** No strategy with at most `3e + 1` games picks the best of three against `e`
lies. -/
theorem not_picks_of_le (e N : ℕ) (hN : N ≤ 3 * e + 1) (t : Strategy 3 (Fin 3) N) :
    ¬ LiarPicks e t := by
  intro hp
  have ho0 : Open e (fun _ _ => 0) := by simp [Open, open3, Lw]
  have hc0 : capL e (fun _ _ => 0) = 0 := by simp [capL, cap3, Lw]
  obtain ⟨ω, hω⟩ := exists_open_path e t (fun _ _ => 0) ho0 (by omega)
  have key : ∀ y z : Fin 3, y ≠ z → Lw (finWins t (fun _ _ => 0) ω) y ≤ e →
      Lw (finWins t (fun _ _ => 0) ω) z ≤ e → False := by
    intro y z hyz hy hz
    obtain ⟨σ, hσ, hσu⟩ := exists_order_L (finWins t (fun _ _ => 0) ω) y
    obtain ⟨τ, hτ, hτu⟩ := exists_order_L (finWins t (fun _ _ => 0) ω) z
    have g1 := hp σ ω (by rw [upsets_eq_ups, hσu]; exact hy)
    have g2 := hp τ ω (by rw [upsets_eq_ups, hτu]; exact hz)
    have u1 : ∀ x y : Fin 3, WinnerCorrect x σ → WinnerCorrect y σ → x = y := by
      intro x y hx hy
      unfold WinnerCorrect at hx hy
      exact σ.injective (Fin.ext (by omega))
    have u2 : ∀ x y : Fin 3, WinnerCorrect x τ → WinnerCorrect y τ → x = y := by
      intro x y hx hy
      unfold WinnerCorrect at hx hy
      exact τ.injective (Fin.ext (by omega))
    exact hyz ((u1 _ _ hσ g1).trans (u2 _ _ g2 hτ))
  unfold Open open3 at hω
  rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key 0 1 (by decide) h1 h2
  · exact key 0 2 (by decide) h1 h2
  · exact key 1 2 (by decide) h1 h2

/-- **Picking the best of 3 against `e` lies needs exactly `3e + 2` games** (exact horizon):
`LiarPickable 3 e N ↔ 3e + 2 ≤ N`, for every `e` and `N`; no probability parameter. -/
theorem liarPickable_three_iff (e N : ℕ) : LiarPickable 3 e N ↔ 3 * e + 2 ≤ N := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    exact not_picks_of_le e N (by omega) t ht
  · intro h; exact ⟨_, ub_picks e N h⟩

theorem liarPickNumber_three (e : ℕ) : liarPickNumber 3 e = 3 * e + 2 := by
  unfold liarPickNumber
  have : {N | LiarPickable 3 e N} = {N | 3 * e + 2 ≤ N} := by
    ext N; simp [liarPickable_three_iff]
  rw [this]
  apply le_antisymm
  · exact Nat.sInf_le (by simp)
  · exact le_csInf ⟨3 * e + 2, by simp⟩ (fun b hb => hb)

end MM33P2
