import MM33P3.Poset.OsumCard
import Q2.PendantCount
import Mathlib.Data.Nat.Fib.Basic

/-!
# Band posets have linear loss

`band n` on `Fin n`: `i ≺ j` iff `i + 2 ≤ j`, so only consecutive elements are incomparable
(the band poset `B(n,2)`). Results (kernel):
* `card_Ext_band`: `e(B(n,2)) = F_{n+1}` (Fibonacci, `Nat.fib (n + 1)`).
* `fR_band`: `f(B(n,2)) = ⌊n/2⌋`.
So `λ(B(n,2)) = log₂ F_{n+1} − ⌊n/2⌋ ≈ 0.194 n`.
Tools: `fR_split` / `card_Ext_split_at` (Theorem A for a cut at a value threshold on `Fin n`) and
`Ext_eq_of_implied` (adding relations implied by two-step chains does not change the extensions).
-/

namespace NoisyTournament.Q2

open Finset NoisyTournament.LB NoisyTournament.P3

section Cut

/-- Relabelling along `Fin.cast` changes nothing. -/
theorem Ext_comp_cast {n m : ℕ} (h : m = n) (r : Fin n → Fin n → Prop) :
    (Ext (fun x y : Fin m => r (Fin.cast h x) (Fin.cast h y))).card = (Ext r).card := by
  subst h
  simp

theorem fR_comp_cast {n m : ℕ} (h : m = n) (r : Fin n → Fin n → Prop) :
    fR (fun x y : Fin m => r (Fin.cast h x) (Fin.cast h y)) = fR r := by
  subst h
  simp

theorem Ext_nonempty_comp_cast {n m : ℕ} (h : m = n) (r : Fin n → Fin n → Prop) :
    (Ext (fun x y : Fin m => r (Fin.cast h x) (Fin.cast h y))).Nonempty ↔ (Ext r).Nonempty := by
  subst h
  simp

variable {n : ℕ}

/-- Lower part of `r` below the threshold `s`. -/
def lowPart (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n) : Fin s → Fin s → Prop :=
  fun i j => r ⟨i, by omega⟩ ⟨j, by omega⟩

/-- Upper part of `r` from the threshold `s` on. -/
def highPart (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n) : Fin (n - s) → Fin (n - s) → Prop :=
  fun i j => r ⟨s + i, by omega⟩ ⟨s + j, by omega⟩

theorem cut_eq_osum (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n)
    (hcross : ∀ x y : Fin n, x.val < s → s ≤ y.val → r x y)
    (hno : ∀ x y : Fin n, s ≤ x.val → y.val < s → ¬ r x y) :
    (fun x y : Fin (s + (n - s)) => r (Fin.cast (by omega) x) (Fin.cast (by omega) y)) =
      osum (lowPart r s hs) (highPart r s hs) := by
  funext x y
  apply propext
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left j => simp [lowPart, Fin.cast]
    | right j =>
      simp only [osum_LR, iff_true]
      exact hcross _ _ (by simp [Fin.cast]) (by simp [Fin.cast])
  | right i =>
    induction y using Fin.addCases with
    | left j =>
      simp only [osum_RL, iff_false]
      exact hno _ _ (by simp [Fin.cast]) (by simp [Fin.cast])
    | right j => simp [highPart, Fin.cast]

/-- **Cut at a threshold (Theorem A).** -/
theorem fR_split (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n)
    (hcross : ∀ x y : Fin n, x.val < s → s ≤ y.val → r x y)
    (hno : ∀ x y : Fin n, s ≤ x.val → y.val < s → ¬ r x y)
    (hL : (Ext (lowPart r s hs)).Nonempty) (hU : (Ext (highPart r s hs)).Nonempty) :
    fR r = fR (lowPart r s hs) + fR (highPart r s hs) := by
  have h : s + (n - s) = n := by omega
  rw [← fR_comp_cast h r, cut_eq_osum r s hs hcross hno, fR_osum hL hU]

theorem card_Ext_split_at (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n)
    (hcross : ∀ x y : Fin n, x.val < s → s ≤ y.val → r x y)
    (hno : ∀ x y : Fin n, s ≤ x.val → y.val < s → ¬ r x y) :
    (Ext r).card = (Ext (lowPart r s hs)).card * (Ext (highPart r s hs)).card := by
  have h : s + (n - s) = n := by omega
  rw [← Ext_comp_cast h r, cut_eq_osum r s hs hcross hno, card_Ext_osum]

theorem Ext_nonempty_split (r : Fin n → Fin n → Prop) (s : ℕ) (hs : s ≤ n)
    (hcross : ∀ x y : Fin n, x.val < s → s ≤ y.val → r x y)
    (hno : ∀ x y : Fin n, s ≤ x.val → y.val < s → ¬ r x y)
    (hL : (Ext (lowPart r s hs)).Nonempty) (hU : (Ext (highPart r s hs)).Nonempty) :
    (Ext r).Nonempty := by
  have h : s + (n - s) = n := by omega
  rw [← Ext_nonempty_comp_cast h r, cut_eq_osum r s hs hcross hno]
  exact Ext_osum_nonempty_iff.2 ⟨hL, hU⟩

/-- Adding relations implied by two-step chains does not change the linear extensions. -/
theorem Ext_eq_of_implied (r r' : Fin n → Fin n → Prop) (h1 : ∀ x y, r x y → r' x y)
    (h2 : ∀ x y, r' x y → r x y ∨ ∃ z, r x z ∧ r z y) : Ext r' = Ext r := by
  apply Finset.Subset.antisymm (Ext_anti h1)
  intro σ hσ
  rw [mem_Ext] at hσ ⊢
  intro x y hxy
  rcases h2 x y hxy with h | ⟨z, hxz, hzy⟩
  · exact hσ x y h
  · exact (hσ x z hxz).trans (hσ z y hzy)

end Cut

/-! ### Band posets -/

/-- `B(n,2)`: `i ≺ j` iff `i + 2 ≤ j`. -/
def band (n : ℕ) (i j : Fin n) : Prop := i.val + 2 ≤ j.val

theorem band_nonempty (n : ℕ) : (Ext (band n)).Nonempty :=
  Ext_nonempty_of_potential (fun x => x.val) (fun x y h => by simp only [band] at h; omega)

theorem low_band {n : ℕ} (s : ℕ) (hs : s ≤ n) : lowPart (band n) s hs = band s := by
  funext i j; simp [lowPart, band]

theorem high_band {n : ℕ} (s : ℕ) (hs : s ≤ n) : highPart (band n) s hs = band (n - s) := by
  funext i j; simp [highPart, band]; omega

/-- The child `i < i+1`: `B(i+1) ⊕ B(n-i-1)`. -/
theorem fR_band_child_lt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    fR (addEdge (band n) i ⟨i.val + 1, hi⟩) = fR (band (i.val + 1)) + fR (band (n - (i.val + 1))) ∧
    (Ext (addEdge (band n) i ⟨i.val + 1, hi⟩)).card =
      (Ext (band (i.val + 1))).card * (Ext (band (n - (i.val + 1)))).card := by
  have hs : i.val + 1 ≤ n := by omega
  have hcross : ∀ x y : Fin n, x.val < i.val + 1 → i.val + 1 ≤ y.val →
      addEdge (band n) i ⟨i.val + 1, hi⟩ x y := by
    intro x y hx hy
    simp only [addEdge, band, Fin.ext_iff]
    omega
  have hno : ∀ x y : Fin n, i.val + 1 ≤ x.val → y.val < i.val + 1 →
      ¬ addEdge (band n) i ⟨i.val + 1, hi⟩ x y := by
    intro x y hx hy
    simp only [addEdge, band, Fin.ext_iff]
    omega
  have hL : lowPart (addEdge (band n) i ⟨i.val + 1, hi⟩) (i.val + 1) hs = band (i.val + 1) := by
    funext a b; simp [lowPart, addEdge, band, Fin.ext_iff]; omega
  have hU : highPart (addEdge (band n) i ⟨i.val + 1, hi⟩) (i.val + 1) hs = band (n - (i.val + 1)) := by
    funext a b; simp [highPart, addEdge, band, Fin.ext_iff]; omega
  constructor
  · rw [fR_split _ (i.val + 1) hs hcross hno (by rw [hL]; exact band_nonempty _)
      (by rw [hU]; exact band_nonempty _), hL, hU]
  · rw [card_Ext_split_at _ (i.val + 1) hs hcross hno, hL, hU]

/-- The two-element order `1 < 0` on `Fin 2`. -/
def rev2 (a b : Fin 2) : Prop := a.val = 1 ∧ b.val = 0

theorem rev2_nonempty : (Ext rev2).Nonempty :=
  Ext_nonempty_of_potential (fun x => 1 - x.val) (fun x y h => by simp only [rev2] at h; omega)

theorem card_Ext_rev2 : (Ext rev2).card = 1 := by
  apply le_antisymm
  · apply Finset.card_le_one.2
    intro σ hσ τ hτ
    rw [mem_Ext] at hσ hτ
    have hs := hσ 1 0 ⟨rfl, rfl⟩
    have ht := hτ 1 0 ⟨rfl, rfl⟩
    have e : ∀ π : Equiv.Perm (Fin 2), π 1 < π 0 → π 1 = 0 ∧ π 0 = 1 := by
      intro π h
      constructor
      · apply Fin.ext; have := (π 0).isLt; have : (π 1).val < (π 0).val := h; omega
      · apply Fin.ext; have := (π 0).isLt; have : (π 1).val < (π 0).val := h; omega
    obtain ⟨a1, a0⟩ := e σ hs
    obtain ⟨b1, b0⟩ := e τ ht
    ext x
    fin_cases x <;> simp [a1, a0, b1, b0]
  · exact Finset.card_pos.2 rev2_nonempty

theorem fR_rev2 : fR rev2 = 0 :=
  fE_eq_zero_of_card_le_one (by rw [card_Ext_rev2])

theorem card_Ext_band_small {n : ℕ} (hn : n ≤ 1) : (Ext (band n)).card = 1 := by
  apply le_antisymm
  · apply Finset.card_le_one.2
    intro σ _ τ _
    ext x
    have := x.isLt
    have h1 := (σ x).isLt
    have h2 := (τ x).isLt
    omega
  · exact Finset.card_pos.2 (band_nonempty n)

theorem fR_band_small {n : ℕ} (hn : n ≤ 1) : fR (band n) = 0 :=
  fE_eq_zero_of_card_le_one (by rw [card_Ext_band_small hn])

/-- The child `i+1 < i`: `B(i) ⊕ C₂ ⊕ B(n-i-2)`. -/
theorem fR_band_child_gt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    fR (addEdge (band n) ⟨i.val + 1, hi⟩ i) = fR (band i.val) + fR (band (n - i.val - 2)) ∧
    (Ext (addEdge (band n) ⟨i.val + 1, hi⟩ i)).card =
      (Ext (band i.val)).card * (Ext (band (n - i.val - 2))).card := by
  set r := addEdge (band n) ⟨i.val + 1, hi⟩ i with hr
  -- the transitively completed relation
  set r' : Fin n → Fin n → Prop := fun x y => x.val + 2 ≤ y.val ∨ (x.val = i.val + 1 ∧ y.val = i.val) ∨
    (x.val + 1 = i.val ∧ y.val = i.val) ∨ (x.val = i.val + 1 ∧ y.val = i.val + 2) with hr'
  have hE : Ext r' = Ext r := by
    apply Ext_eq_of_implied
    · intro x y h
      simp only [hr, addEdge, band, Fin.ext_iff] at h
      simp only [hr']
      omega
    · intro x y h
      simp only [hr'] at h
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · left; right; exact ⟨Fin.ext h.1, Fin.ext h.2⟩
      · right
        refine ⟨⟨i.val + 1, hi⟩, ?_, Or.inr ⟨rfl, Fin.ext h.2⟩⟩
        left; simp only [band]; omega
      · right
        refine ⟨i, Or.inr ⟨Fin.ext h.1, rfl⟩, ?_⟩
        left; simp only [band]; omega
  have hs : i.val ≤ n := by omega
  have hcross : ∀ x y : Fin n, x.val < i.val → i.val ≤ y.val → r' x y := by
    intro x y hx hy; simp only [hr']; omega
  have hno : ∀ x y : Fin n, i.val ≤ x.val → y.val < i.val → ¬ r' x y := by
    intro x y hx hy; simp only [hr']; omega
  have hL : lowPart r' i.val hs = band i.val := by
    funext a b; simp only [lowPart, hr', band]; apply propext; omega
  -- the upper part, split again after two elements
  set h2 := highPart r' i.val hs with hh2
  have hs2 : 2 ≤ n - i.val := by omega
  have hcross2 : ∀ x y : Fin (n - i.val), x.val < 2 → 2 ≤ y.val → h2 x y := by
    intro x y hx hy; simp only [hh2, highPart, hr']; omega
  have hno2 : ∀ x y : Fin (n - i.val), 2 ≤ x.val → y.val < 2 → ¬ h2 x y := by
    intro x y hx hy; simp only [hh2, highPart, hr']; omega
  have hL2 : lowPart h2 2 hs2 = rev2 := by
    funext a b; simp only [lowPart, hh2, highPart, hr', rev2]; apply propext
    have := a.isLt; have := b.isLt; omega
  have hU2 : highPart h2 2 hs2 = band (n - i.val - 2) := by
    funext a b; simp only [highPart, hh2, hr', band]; apply propext; omega
  have hne2 : (Ext h2).Nonempty := Ext_nonempty_split h2 2 hs2 hcross2 hno2
    (by rw [hL2]; exact rev2_nonempty) (by rw [hU2]; exact band_nonempty _)
  constructor
  · rw [fR, ← hE, ← fR]
    rw [fR_split r' i.val hs hcross hno (by rw [hL]; exact band_nonempty _) hne2, hL]
    rw [fR_split h2 2 hs2 hcross2 hno2 (by rw [hL2]; exact rev2_nonempty)
      (by rw [hU2]; exact band_nonempty _), hL2, hU2, fR_rev2, zero_add]
  · rw [← hE, card_Ext_split_at r' i.val hs hcross hno, hL, card_Ext_split_at h2 2 hs2 hcross2 hno2,
      hL2, hU2, card_Ext_rev2, one_mul]

/-- **`e(B(n,2)) = F_{n+1}`.** -/
theorem card_Ext_band : ∀ n : ℕ, (Ext (band n)).card = Nat.fib (n + 1)
  | 0 => by rw [card_Ext_band_small (by norm_num)]; rfl
  | 1 => by rw [card_Ext_band_small (by norm_num)]; rfl
  | n + 2 => by
      have hi : (n : ℕ) + 1 < n + 2 := by omega
      have hsplit := card_Ext_split (band (n + 2)) (x := ⟨n, by omega⟩) (y := ⟨n + 1, hi⟩)
        (by simp [Fin.ext_iff])
      have c1 := (fR_band_child_lt (n := n + 2) ⟨n, by omega⟩ hi).2
      have c2 := (fR_band_child_gt (n := n + 2) ⟨n, by omega⟩ hi).2
      simp only at c1 c2
      rw [hsplit, c1, c2, card_Ext_band (n + 1), card_Ext_band n,
        card_Ext_band_small (n := n + 2 - (n + 1)) (by omega),
        card_Ext_band_small (n := n + 2 - n - 2) (by omega)]
      rw [show n + 2 + 1 = (n + 1) + 2 from rfl, Nat.fib_add_two (n := n + 1)]
      ring

/-- **`f(B(n,2)) = ⌊n/2⌋`.** -/
theorem fR_band : ∀ n : ℕ, fR (band n) = n / 2
  | 0 => by rw [fR_band_small (by norm_num)]
  | 1 => by rw [fR_band_small (by norm_num)]
  | n + 2 => by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        obtain ⟨a, b, hab, hba, h1, h2⟩ := succ_le_fR_iff.1 (show (n + 2) / 2 + 1 ≤ fR (band (n + 2)) by omega)
        -- a and b must be consecutive
        have hnot : ∀ x y : Fin (n + 2), band (n + 2) x y → ¬ (Ext (addEdge (band (n + 2)) y x)).Nonempty := by
          intro x y hxy ⟨σ, hσ⟩
          rw [mem_Ext] at hσ
          exact lt_asymm (hσ x y (Or.inl hxy)) (hσ y x (Or.inr ⟨rfl, rfl⟩))
        have hne_self : ∀ x : Fin (n + 2), ¬ (Ext (addEdge (band (n + 2)) x x)).Nonempty := by
          intro x ⟨σ, hσ⟩
          rw [mem_Ext] at hσ
          exact lt_irrefl _ (hσ x x (Or.inr ⟨rfl, rfl⟩))
        -- in either orientation one child is `i+1 < i`
        have key : ∀ i : Fin (n + 2), ∀ hi : i.val + 1 < n + 2,
            (n + 2) / 2 ≤ fR (addEdge (band (n + 2)) ⟨i.val + 1, hi⟩ i) → False := by
          intro i hi h
          rw [(fR_band_child_gt i hi).1, fR_band i.val, fR_band (n + 2 - i.val - 2)] at h
          have := i.isLt
          omega
        rcases lt_trichotomy a.val b.val with hlt' | heq | hgt
        · by_cases hc : a.val + 2 ≤ b.val
          · exact hnot a b hc hba
          · have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hb] at h2
            exact key a (by omega) h2
        · exact hne_self a (by rw [show b = a from Fin.ext heq.symm] at hab; exact hab)
        · by_cases hc : b.val + 2 ≤ a.val
          · exact hnot b a hc hab
          · have ha : a = ⟨b.val + 1, by omega⟩ := Fin.ext (by simp; omega)
            rw [ha] at h1
            exact key b (by omega) h1
      · -- the game 0 vs 1
        have hi : (0 : ℕ) + 1 < n + 2 := by omega
        have c1 := (fR_band_child_lt (n := n + 2) ⟨0, by omega⟩ hi).1
        have c2 := (fR_band_child_gt (n := n + 2) ⟨0, by omega⟩ hi).1
        simp only at c1 c2
        rw [fR_band_small (n := 0 + 1) (by norm_num), fR_band (n + 2 - (0 + 1))] at c1
        rw [fR_band_small (n := 0) (by norm_num), fR_band (n + 2 - 0 - 2)] at c2
        have hk : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [hk]
        apply succ_le_fR_iff.2
        refine ⟨⟨0, by omega⟩, ⟨0 + 1, hi⟩, ?_, ?_, ?_, ?_⟩
        · exact Ext_nonempty_of_potential (fun x => x.val) (fun x y h => by
            simp only [addEdge, band, Fin.ext_iff] at h; omega)
        · exact Ext_nonempty_of_potential (fun x => if x.val = 0 then 1 else if x.val = 1 then 0 else x.val)
            (fun x y h => by simp only [addEdge, band, Fin.ext_iff] at h; split_ifs <;> omega)
        · rw [c1]; omega
        · rw [c2]; omega

/-- `λ(B(n,2)) = log₂ F_{n+1} − ⌊n/2⌋`. -/
theorem loss_band (n : ℕ) : loss (band n) = Real.logb 2 (Nat.fib (n + 1) : ℝ) - ((n / 2 : ℕ) : ℝ) := by
  simp only [loss, card_Ext_band, fR_band]

theorem three_pow_le_fib : ∀ n : ℕ, 3 ^ n ≤ 2 ^ n * Nat.fib (n + 2)
  | 0 => by simp
  | 1 => by simp [Nat.fib_add_two]
  | n + 2 => by
      have h1 := three_pow_le_fib (n + 1)
      have h0 := three_pow_le_fib n
      have hf : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1 + 2) := by
        rw [show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two]
      rw [hf, pow_succ, pow_succ, pow_succ 2 (n + 1), pow_succ 2 n]
      rw [pow_succ, pow_succ 2 n] at h1
      have e3 : n + 1 + 2 = n + 3 := rfl
      rw [e3] at h1 ⊢
      have k1 : 2 ^ n * 2 * 2 * (Nat.fib (n + 2) + Nat.fib (n + 3)) =
          4 * (2 ^ n * Nat.fib (n + 2)) + 2 * (2 ^ n * 2 * Nat.fib (n + 3)) := by ring
      have k2 : 3 ^ n * 3 * 3 = 9 * 3 ^ n := by ring
      rw [k1, k2]
      omega

/-- **Linear loss**: `λ(B(n+1,2)) ≥ n (log₂ 3 − 1) − (n+1)/2`, and `log₂ 3 − 1 > 1/2`. -/
theorem loss_band_ge (n : ℕ) :
    (n : ℝ) * (Real.logb 2 3 - 1) - ((n + 1) / 2 : ℝ) ≤ loss (band (n + 1)) := by
  rw [loss_band]
  have hfib : (3 : ℝ) ^ n ≤ 2 ^ n * (Nat.fib (n + 1 + 1) : ℝ) := by
    exact_mod_cast three_pow_le_fib n
  have hpos : (0 : ℝ) < (Nat.fib (n + 1 + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.2 (by omega)
  have hlog : (n : ℝ) * Real.logb 2 3 ≤ n + Real.logb 2 (Nat.fib (n + 1 + 1) : ℝ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hfib
    rw [Real.logb_mul (by positivity) hpos.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hdiv : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : ((n + 1) / 2 : ℕ) * 2 ≤ n + 1 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  linarith

theorem logb_two_three_gt : (3 : ℝ) / 2 < Real.logb 2 3 := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (8 : ℝ) < 9)
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

/-- **The loss of `B(n,2)` is unbounded.** -/
theorem loss_band_unbounded (C : ℝ) : ∃ n, C < loss (band n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 1) / (Real.logb 2 3 - 3 / 2))
  refine ⟨n + 1, lt_of_lt_of_le ?_ (loss_band_ge n)⟩
  have hc : 0 < Real.logb 2 3 - 3 / 2 := by linarith [logb_two_three_gt]
  rw [div_lt_iff₀ hc] at hn
  nlinarith

end NoisyTournament.Q2
