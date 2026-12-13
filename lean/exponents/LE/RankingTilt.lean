module

public import LE.Limit

@[expose] public section

open scoped BigOperators
open Filter Topology
noncomputable section

namespace LE

private def Interval (K N : ℕ) := Pair K × Fin (N+1) × Fin (N+1)

/-- A fixed schedule with at most one interval slot per unordered pair. A slot
may be blank, and intervals belonging to different pairs may overlap. -/
abbrev IntervalSchedule (K N : ℕ) := Fin (Fintype.card (Pair K)) → Option (Pair K × Fin (N+1) × Fin (N+1))

def covers {K N : ℕ} (it : Option (Pair K × Fin (N+1) × Fin (N+1))) (j : Fin N) (e : Pair K) : Prop :=
  match it with
  | none => False
  | some (q,s,t) => q = e ∧ s.val ≤ j.val ∧ j.val < t.val

instance {K N : ℕ} (it : Option (Pair K × Fin (N+1) × Fin (N+1))) (j : Fin N) (e : Pair K) :
    Decidable (covers it j e) := by unfold covers; split <;> infer_instance

def intervalWeights {K N : ℕ} (a : ℝ) (g : IntervalSchedule K N) (j : Fin N) (e : Pair K) : ℝ :=
  if ∃ i, covers (g i) j e then 1-a else a

/-- T3's ranking schedule union bound. The only hypothesis beyond the tournament
model is the deterministic assertion that every error path admits a covering
schedule. The explicit polynomial counts both endpoints independently. -/
theorem conditionalError_le_of_interval_cover {K N : ℕ} {A : Type*} [DecidableEq A]
    (_hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (σ : Order K) (t : Strategy K N A) (correct : Order K → A)
    (hcover : ∀ z, t.guess z ≠ correct σ → ∃ g : IntervalSchedule K N,
      t.score (signScore σ (intervalWeights (1/(K:ℝ)) g)) z ≤ 1/(K:ℝ)*(Fintype.card (Pair K)-1:ℕ)) :
    conditionalError p σ t correct ≤
      ((1+Fintype.card (Pair K)*(N+1)^2)^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(Fintype.card (Pair K)-1 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) := by
  let a : ℝ := 1/(K:ℝ)
  let L := Fintype.card (Pair K)
  have hm := conditionalError_le_of_tilt_cover hp hp' a (a*(L-1:ℕ)) σ t correct
    (intervalWeights (K := K) (N := N) a) (fun i j e => by unfold intervalWeights; split <;> simp) hcover
  have hC : Fintype.card (IntervalSchedule K N) = (1+L*(N+1)^2)^L := by
    simp [IntervalSchedule, Fintype.card_prod, pow_two, Nat.add_comm 1, L]
  rw [hC] at hm
  exact hm

/-- At two players, a winner guess uniquely specifies a complete ranking. -/
def twoOrder (x : Fin 2) : Order 2 := Equiv.swap x 0

private lemma twoOrder_first (σ : Order 2) : twoOrder (first (by decide) σ) = σ := by
  have h0 : σ (first (by decide) σ) = 0 := by simp [first]
  have hx : twoOrder (first (by decide) σ) (first (by decide) σ) = 0 := by simp [twoOrder]
  apply Equiv.ext
  intro y
  by_cases hy : y = first (by decide) σ
  · rw [hy,h0,hx]
  · have hσ : σ y ≠ 0 := fun h => hy (σ.injective (h.trans h0.symm))
    have hy' : twoOrder (first (by decide) σ) y ≠ 0 :=
      fun h => hy ((twoOrder (first (by decide) σ)).injective (h.trans hx.symm))
    have hy1 : σ y = 1 := by
      apply Fin.ext
      have hval := (σ y).isLt
      have hn : (σ y).val ≠ 0 := fun h => hσ (Fin.ext h)
      omega
    have hy2 : twoOrder (first (by decide) σ) y = 1 := by
      apply Fin.ext
      have hval := (twoOrder (first (by decide) σ) y).isLt
      have hn : (twoOrder (first (by decide) σ) y).val ≠ 0 := fun h => hy' (Fin.ext h)
      omega
    exact hy2.trans hy1.symm

private lemma twoOrder_inj : Function.Injective twoOrder := by
  intro x y h
  have hx : twoOrder x x = 0 := by simp [twoOrder]
  have hy : twoOrder y y = 0 := by simp [twoOrder]
  exact (twoOrder x).injective (hx.trans (h.symm ▸ hy).symm)

private lemma twoOrder_correct (x : Fin 2) (σ : Order 2) :
    twoOrder x = σ ↔ x = first (by decide) σ := by
  have h := twoOrder_first σ
  exact ⟨fun e => twoOrder_inj (e.trans h.symm), fun e => (congrArg twoOrder e).trans h⟩

private lemma guess_map {Q A B : Type*} {n : ℕ} (f : A → B) (t : Tree Q A n) (z : Path n) :
    (t.map f).guess z = f (t.guess z) := by
  induction t with
  | leaf => rfl
  | node e l r ihl ihr => cases hz : z 0 <;> simp [Tree.map, Tree.guess, hz, ihl, ihr]

private lemma weight_map {Q A B : Type*} {n : ℕ} (f : A → B) (t : Tree Q A n) (θ : Q → ℝ) (z : Path n) :
    (t.map f).weight θ z = t.weight θ z := by
  induction t with
  | leaf => rfl
  | node e l r ihl ihr => cases z 0 <;> simp [Tree.map, Tree.weight, ihl, ihr]

/-- A ranking implementation of T3's two-player forest: compare the only pair,
then use the order specified by the winning root. -/
def twoRanking (n : ℕ) : NoisyTournament.Strategy 2 (Order 2) n :=
  toShared ((Forest.strategy (by decide) n (Forest.init 2)).map twoOrder)

/-- At K=2, converting the forest's winner into a ranking preserves success. -/
theorem twoRanking_success (p : ℝ) (n : ℕ) :
    NoisyTournament.successR p (twoRanking n) = NoisyTournament.successW p (Forest.winner (K := 2) (by decide) n) := by
  rw [← ranking_success_normalize, ← winner_success_normalize (by decide : 0 < 2), twoRanking, Forest.winner,
    normalize_toShared, normalize_toShared]
  simp [success, likelihood, guess_map, weight_map, twoOrder_correct]

/-- The exact ranking exponent at two players, for any attained optimal values. -/
theorem optimal_two_ranking_exponent {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (v : ℕ → ℝ) (hv : ∀ n, NoisyTournament.IsOptimalR p 2 n (v n)) :
    Tendsto (fun n : ℕ => -Real.log (1-v n)/(n:ℝ)) atTop (𝓝 (cher p (1/2))) := by
  let A : ℝ := 4^(Fintype.card (Pair 2))*Real.exp (logOdds p*(1/(2:ℝ)*(2-2:ℕ)))
  apply exponent_of_finite_bounds _ _ A (Nat.factorial 2:ℝ) (logOdds p) 2 1 (by positivity [A]) (by positivity)
  · intro n
    obtain ⟨t,ht⟩ := (hv n).2
    rw [← ht]
    simpa [NoisyTournament.successR] using shared_ranking_error_lower (show 2 ≤ 2 by decide) hp hp' t
  · intro n
    calc
      _ ≤ 1 - NoisyTournament.successR p (twoRanking n) := sub_le_sub_left ((hv n).1 _) _
      _ ≤ _ := by
        rw [twoRanking_success]
        simpa [A,mul_left_comm,mul_assoc] using Forest.winner_error_upper (N := n) (show 2 ≤ 2 by decide) hp hp'

end LE
