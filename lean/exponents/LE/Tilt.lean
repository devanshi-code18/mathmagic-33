module

public import LE.Finite

@[expose] public section

open scoped BigOperators

noncomputable section

namespace LE

/-- The Bernoulli Chernoff coefficient at parameter `a`. -/
def coefficient (p a : ℝ) : ℝ := p ^ (1-a) * (1-p) ^ a + (1-p) ^ (1-a) * p ^ a

def cher (p a : ℝ) : ℝ := -Real.log (coefficient p a)

def logOdds (p : ℝ) : ℝ := Real.log p - Real.log (1-p)

def sign (ref outcome : Bool) : ℝ := if outcome = ref then 1 else -1

def signScore {K: ℕ} (s : Order K) (schedule : Fin N → Pair K → ℝ) :
    Fin N → Pair K → Bool → ℝ := fun j e o => schedule j e * sign (honest s e) o

theorem coefficient_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    0 < coefficient p a := by
  have hq : 0 < 1-p := by linarith
  unfold coefficient
  positivity

theorem coefficient_pow {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) (N : ℕ) :
    coefficient p a ^ N = Real.exp (-(N:ℝ) * cher p a) := by
  rw [cher, neg_mul_neg, Real.exp_nat_mul, Real.exp_log (coefficient_pos hp hp' a)]

lemma logOdds_nonneg {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) : 0 ≤ logOdds p := by
  exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))

lemma tilt_pair_identity {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    p * Real.exp (-logOdds p * a) + (1-p) * Real.exp (logOdds p * a) = coefficient p a := by
  have hq : 0 < 1 - p := by linarith
  have h₁ : p * Real.exp (-logOdds p * a) = p ^ (1-a) * (1-p) ^ a := by
    calc
      _ = Real.exp (Real.log p) * Real.exp (-logOdds p * a) := by rw [Real.exp_log hp]
      _ = _ := by
        rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold logOdds
        ring
  have h₂ : (1-p) * Real.exp (logOdds p * a) = (1-p) ^ (1-a) * p ^ a := by
    calc
      _ = Real.exp (Real.log (1-p)) * Real.exp (logOdds p * a) := by rw [Real.exp_log hq]
      _ = _ := by
        rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos hp, ← Real.exp_add, ← Real.exp_add]
        congr 1
        unfold logOdds
        ring
  rw [h₁, h₂, coefficient]

lemma coefficient_symm (p a : ℝ) : coefficient p (1-a) = coefficient p a := by
  unfold coefficient
  have h : 1 - (1 - a) = a := by ring
  rw [h]
  ring

/-- A fixed schedule with either `a` or `1-a` at each time and pair has the same
exponential moment even though the query itself is adaptive. -/
theorem tournament_tilt_moment {K N : ℕ} {A : Type*} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (a : ℝ) (s : Order K) (t : Strategy K N A) (g : Fin N → Pair K → ℝ)
    (hg : ∀ j e, g j e = a ∨ g j e = 1-a) :
    ∑ z, likelihood p s t z * Real.exp (-logOdds p * t.score (signScore s g) z) =
      coefficient p a ^ N := by
  apply Tree.exp_score_moment
  intro j e
  have hid := tilt_pair_identity hp hp' (g j e)
  have hneg : -logOdds p * (g j e * -1) = logOdds p * g j e := by ring
  have hcoef : coefficient p (g j e) = coefficient p a := by
    rcases hg j e with h|h
    · rw [h]
    · rw [h, coefficient_symm]
  rw [hcoef] at hid
  cases he : honest s e <;>
    simp only [truthBias, signScore, sign, he, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, hneg]
  · rw [show 1 - (1-p) = p by ring]
    exact hid
  · rw [add_comm]
    exact hid

/-- Finite union and exponential Markov bound. `hcover` is the deterministic
covering obligation; the choice of witness can depend on the entire path. -/
theorem conditionalError_le_of_tilt_cover {K N : ℕ} {A : Type*} [DecidableEq A]
    {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (a B : ℝ) (s : Order K) (t : Strategy K N A) (correct : Order K → A)
    (g : ι → Fin N → Pair K → ℝ) (hg : ∀ i j e, g i j e = a ∨ g i j e = 1-a)
    (hcover : ∀ z, t.guess z ≠ correct s → ∃ i, t.score (signScore s (g i)) z ≤ B) :
    conditionalError p s t correct ≤ (Fintype.card ι : ℝ) *
      Real.exp (logOdds p * B) * Real.exp (-(N:ℝ) * cher p a) := by
  classical
  let W (i : ι) (z : Path N) := Real.exp (logOdds p * B) *
      (likelihood p s t z * Real.exp (-logOdds p * t.score (signScore s (g i)) z))
  have hmass z : 0 ≤ likelihood p s t z :=
    Tree.weight_nonneg _ (truthBias_range (by linarith) hp'.le s) t z
  have hw i z : 0 ≤ W i z := by
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hmass z) (Real.exp_nonneg _))
  have hterm (z : Path N) :
      (if t.guess z = correct s then 0 else likelihood p s t z) ≤ ∑ i, W i z := by
    split
    · exact Finset.sum_nonneg fun i _ => hw i z
    · rename_i hz
      obtain ⟨i, hi⟩ := hcover z hz
      calc
        _ ≤ W i z := by
          have hE : 1 ≤ Real.exp (logOdds p * B + (-logOdds p * t.score (signScore s (g i)) z)) := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            have hn := mul_nonneg (logOdds_nonneg hp hp') (sub_nonneg.mpr hi)
            linarith only [hn, show logOdds p * (B - t.score (signScore s (g i)) z) =
              logOdds p * B + -logOdds p * t.score (signScore s (g i)) z by ring]
          calc
            _ ≤ likelihood p s t z * _ := le_mul_of_one_le_right (hmass z) hE
            _ = W i z := by dsimp [W]; rw [Real.exp_add]; ring
        _ ≤ _ := Finset.single_le_sum (fun j _ => hw j z) (Finset.mem_univ i)
  unfold conditionalError
  calc
    _ ≤ ∑ z : Path N, ∑ i, W i z := Finset.sum_le_sum fun z _ => hterm z
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [W, ← Finset.mul_sum]
      simp_rw [tournament_tilt_moment (show 0 < p by linarith) hp' a s t _ (hg _),
        coefficient_pow (show 0 < p by linarith) hp' a N]
      simp [mul_left_comm, mul_assoc]

end LE
