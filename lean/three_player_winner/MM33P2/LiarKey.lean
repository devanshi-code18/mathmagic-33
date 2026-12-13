import MM33LD.W3
import NoisyTournaments.Bellman

/-! # Adversary step for the three-player liar lower bound (see `LiarWin.lean`)

`L_y` (`Lw w y`) = fewest upsets of an order with `y` on top, from win counts `w`:
`L_A = (B beat A) + (C beat A) + min(B beat C, C beat B)`, etc. A game `i–j` won by `i` raises `L_j` by one
and the third player's `L` by one iff `i` was behind in the duel `{i,j}` (`Lw_addWin`).
`abs_step` is the arithmetic core: at an open state (two players with `L ≤ e`) with potential
`Σ min(L, e+1) ≤ 3e`, one of the two answers keeps the state open and raises the potential by at
most one. -/

namespace MM33P2

open NoisyTournament

/-- two of three values are `≤ e` -/
def open3 (e x y z : ℕ) : Prop := (x ≤ e ∧ y ≤ e) ∨ (x ≤ e ∧ z ≤ e) ∨ (y ≤ e ∧ z ≤ e)

/-- `Σ min(·, e + 1)` -/
def cap3 (e x y z : ℕ) : ℕ := min x (e + 1) + min y (e + 1) + min z (e + 1)

theorem abs_step (e x y z s1 s2 : ℕ) (h1 : s1 + s2 ≤ 1) (ho : open3 e x y z)
    (hc : cap3 e x y z ≤ 3 * e) :
    (open3 e x (y + 1) (z + s1) ∧ cap3 e x (y + 1) (z + s1) ≤ cap3 e x y z + 1) ∨
    (open3 e (x + 1) y (z + s2) ∧ cap3 e (x + 1) y (z + s2) ≤ cap3 e x y z + 1) := by
  unfold open3 cap3 at *
  rcases (by omega : s1 = 0 ∧ s2 = 0 ∨ s1 = 1 ∧ s2 = 0 ∨ s1 = 0 ∧ s2 = 1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases (by omega : x ≤ e ∨ e + 1 ≤ x) with hx | hx <;>
  rcases (by omega : y ≤ e ∨ e + 1 ≤ y) with hy | hy <;>
  rcases (by omega : z ≤ e ∨ e + 1 ≤ z) with hz | hz <;>
  simp (disch := omega) only [min_eq_left, min_eq_right] at * <;> omega

lemma open3_12 (e x y z : ℕ) : open3 e x y z ↔ open3 e y x z := by unfold open3; tauto
lemma open3_23 (e x y z : ℕ) : open3 e x y z ↔ open3 e x z y := by unfold open3; tauto
lemma cap3_12 (e x y z : ℕ) : cap3 e x y z = cap3 e y x z := by unfold cap3; ring
lemma cap3_23 (e x y z : ℕ) : cap3 e x y z = cap3 e x z y := by unfold cap3; ring

/-- `L_y`: fewest upsets of an order with `y` on top -/
def Lw (w : Wins 3) : Fin 3 → ℕ
  | 0 => w 1 0 + w 2 0 + min (w 1 2) (w 2 1)
  | 1 => w 0 1 + w 2 1 + min (w 0 2) (w 2 0)
  | 2 => w 0 2 + w 1 2 + min (w 0 1) (w 1 0)

/-- two players still have an order within `e` upsets -/
def Open (e : ℕ) (w : Wins 3) : Prop := open3 e (Lw w 0) (Lw w 1) (Lw w 2)

/-- the adversary's potential `Σ_y min(L_y, e + 1)` -/
def capL (e : ℕ) (w : Wins 3) : ℕ := cap3 e (Lw w 0) (Lw w 1) (Lw w 2)

def Good (e : ℕ) (w w' : Wins 3) : Prop := Open e w' ∧ capL e w' ≤ capL e w + 1

/-- indicator -/
def ind' (b : Prop) [Decidable b] : ℕ := if b then 1 else 0

lemma Lw_01 (w : Wins 3) : Lw (addWin w 0 1) 0 = Lw w 0 ∧ Lw (addWin w 0 1) 1 = Lw w 1 + 1 ∧
    Lw (addWin w 0 1) 2 = Lw w 2 + ind' (w 0 1 < w 1 0) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp, by simp; omega, ?_⟩; simp; split_ifs <;> omega
lemma Lw_10 (w : Wins 3) : Lw (addWin w 1 0) 0 = Lw w 0 + 1 ∧ Lw (addWin w 1 0) 1 = Lw w 1 ∧
    Lw (addWin w 1 0) 2 = Lw w 2 + ind' (w 1 0 < w 0 1) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp; omega, by simp, ?_⟩; simp; split_ifs <;> omega
lemma Lw_02 (w : Wins 3) : Lw (addWin w 0 2) 0 = Lw w 0 ∧ Lw (addWin w 0 2) 2 = Lw w 2 + 1 ∧
    Lw (addWin w 0 2) 1 = Lw w 1 + ind' (w 0 2 < w 2 0) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp, by simp; omega, ?_⟩; simp; split_ifs <;> omega
lemma Lw_20 (w : Wins 3) : Lw (addWin w 2 0) 0 = Lw w 0 + 1 ∧ Lw (addWin w 2 0) 2 = Lw w 2 ∧
    Lw (addWin w 2 0) 1 = Lw w 1 + ind' (w 2 0 < w 0 2) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp; omega, by simp, ?_⟩; simp; split_ifs <;> omega
lemma Lw_12 (w : Wins 3) : Lw (addWin w 1 2) 1 = Lw w 1 ∧ Lw (addWin w 1 2) 2 = Lw w 2 + 1 ∧
    Lw (addWin w 1 2) 0 = Lw w 0 + ind' (w 1 2 < w 2 1) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp, by simp; omega, ?_⟩; simp; split_ifs <;> omega
lemma Lw_21 (w : Wins 3) : Lw (addWin w 2 1) 1 = Lw w 1 + 1 ∧ Lw (addWin w 2 1) 2 = Lw w 2 ∧
    Lw (addWin w 2 1) 0 = Lw w 0 + ind' (w 2 1 < w 1 2) := by
  simp only [Lw, addWin, ind']; refine ⟨by simp; omega, by simp, ?_⟩; simp; split_ifs <;> omega

lemma ind_sum (a b : ℕ) : ind' (a < b) + ind' (b < a) ≤ 1 := by
  unfold ind'; split_ifs <;> omega

/-- **Adversary step.** At an open state with potential `≤ 3e`, against any game one of the two
answers keeps the state open and raises the potential by at most one. -/
theorem key_step (e : ℕ) (w : Wins 3) (ho : Open e w) (hc : capL e w ≤ 3 * e) (i j : Fin 3)
    (hij : i ≠ j) : Good e w (addWin w i j) ∨ Good e w (addWin w j i) := by
  unfold Good Open capL at *
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · -- 0 1
    obtain ⟨a0, a1, a2⟩ := Lw_01 w
    obtain ⟨b0, b1, b2⟩ := Lw_10 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at *
    rw [a0, a1, a2, b0, b1, b2]
    exact abs_step e _ _ _ _ _ (ind_sum _ _) ho hc
  · -- 0 2
    obtain ⟨a0, a2, a1⟩ := Lw_02 w
    obtain ⟨b0, b2, b1⟩ := Lw_20 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk] at *
    rw [a0, a1, a2, b0, b1, b2]
    have ho' : open3 e (Lw w 0) (Lw w 2) (Lw w 1) := by unfold open3 at ho ⊢; tauto
    have hc' : cap3 e (Lw w 0) (Lw w 2) (Lw w 1) ≤ 3 * e := by unfold cap3 at hc ⊢; omega
    have hcap : cap3 e (Lw w 0) (Lw w 2) (Lw w 1) = cap3 e (Lw w 0) (Lw w 1) (Lw w 2) := by
      unfold cap3; ring
    rcases abs_step e _ _ _ _ _ (ind_sum (w 0 2) (w 2 0)) ho' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
    · right; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
  · -- 1 0
    obtain ⟨a0, a1, a2⟩ := Lw_10 w
    obtain ⟨b0, b1, b2⟩ := Lw_01 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at *
    rw [a0, a1, a2, b0, b1, b2]
    have ho' : open3 e (Lw w 1) (Lw w 0) (Lw w 2) := by unfold open3 at ho ⊢; tauto
    have hc' : cap3 e (Lw w 1) (Lw w 0) (Lw w 2) ≤ 3 * e := by unfold cap3 at hc ⊢; omega
    have hcap : cap3 e (Lw w 1) (Lw w 0) (Lw w 2) = cap3 e (Lw w 0) (Lw w 1) (Lw w 2) := by
      unfold cap3; ring
    rcases abs_step e _ _ _ _ _ (ind_sum (w 1 0) (w 0 1)) ho' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
    · right; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
  · -- 1 2 : roles x = L1, y = L2, z = L0
    obtain ⟨a1, a2, a0⟩ := Lw_12 w
    obtain ⟨b1, b2, b0⟩ := Lw_21 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at *
    rw [a0, a1, a2, b0, b1, b2]
    have ho' : open3 e (Lw w 1) (Lw w 2) (Lw w 0) := by unfold open3 at ho ⊢; tauto
    have hc' : cap3 e (Lw w 1) (Lw w 2) (Lw w 0) ≤ 3 * e := by unfold cap3 at hc ⊢; omega
    have hcap : cap3 e (Lw w 1) (Lw w 2) (Lw w 0) = cap3 e (Lw w 0) (Lw w 1) (Lw w 2) := by
      unfold cap3; ring
    rcases abs_step e _ _ _ _ _ (ind_sum (w 1 2) (w 2 1)) ho' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
    · right; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
  · -- 2 0 : roles x = L2, y = L0, z = L1
    obtain ⟨a0, a2, a1⟩ := Lw_20 w
    obtain ⟨b0, b2, b1⟩ := Lw_02 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at *
    rw [a0, a1, a2, b0, b1, b2]
    have ho' : open3 e (Lw w 2) (Lw w 0) (Lw w 1) := by unfold open3 at ho ⊢; tauto
    have hc' : cap3 e (Lw w 2) (Lw w 0) (Lw w 1) ≤ 3 * e := by unfold cap3 at hc ⊢; omega
    have hcap : cap3 e (Lw w 2) (Lw w 0) (Lw w 1) = cap3 e (Lw w 0) (Lw w 1) (Lw w 2) := by
      unfold cap3; ring
    rcases abs_step e _ _ _ _ _ (ind_sum (w 2 0) (w 0 2)) ho' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
    · right; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
  · -- 2 1 : roles x = L2, y = L1, z = L0
    obtain ⟨a1, a2, a0⟩ := Lw_21 w
    obtain ⟨b1, b2, b0⟩ := Lw_12 w
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at *
    rw [a0, a1, a2, b0, b1, b2]
    have ho' : open3 e (Lw w 2) (Lw w 1) (Lw w 0) := by unfold open3 at ho ⊢; tauto
    have hc' : cap3 e (Lw w 2) (Lw w 1) (Lw w 0) ≤ 3 * e := by unfold cap3 at hc ⊢; omega
    have hcap : cap3 e (Lw w 2) (Lw w 1) (Lw w 0) = cap3 e (Lw w 0) (Lw w 1) (Lw w 2) := by
      unfold cap3; ring
    rcases abs_step e _ _ _ _ _ (ind_sum (w 2 1) (w 1 2)) ho' hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega
    · right; refine ⟨?_, ?_⟩
      · unfold open3 at h1 ⊢; tauto
      · rw [← hcap]; unfold cap3 at h2 ⊢; omega

end MM33P2
