import MM33P2.Base
import NoisyTournaments.NetDP

/-!
# P2(a): the K = 3 winner problem is three independent duels

For a path `ω` of any strategy, let `w` be its win counts and, for a duel `{i, j}`,
`L(i,j) = p^(wins of i over j) q^(wins of j over i)`, `Z_ij = L(i,j) + L(j,i)`,
`π_ij = L(i,j) / Z_ij = σ(d_ij)` with `σ(k) = x^k/(1 + x^k)`, `x = p/q`, `d_ij` the net wins.

* `lemma1`: `P(y best | ω) = π_yz π_yv / (1 - P(cycle))`, `P(cycle) = π_AB π_BC π_CA + π_BA π_CB π_AC`
  (exact posterior of the shared model; `postW_factor`: `Σ_{σ: y on top} P(ω|σ) = π_yz π_yv Z_AB Z_AC Z_BC`).
* The duel model: three duels with independent uniform orientations (`Cfg`, 8 configurations), a game
  `i–j` is won by the player the duel `{i,j}` favours with probability `p`, a guess is correct iff the
  guessed player is favoured in both of its duels (so a cyclic configuration loses).
  `duel_posterior`: the posterior of each duel is `π`, and the posterior that `y` wins both of its duels
  is `π_yz π_yv` (independence); `PD` is the marginal probability of the result sequence.
* `successW_eq_duel` (Corollary 1, strategy form): for every strategy and every `p`,
  `successW = (4/3) · successD`; `w3_duel_reduction`: `P_W(3,N) = (4/3) max_t E_D[max_y π_yz π_yv]`.
-/

namespace MM33P2

open Finset NoisyTournament MM33K3

/-! ## Paths under an arbitrary "better" relation -/

section rel

variable {K : ℕ} {α : Type} {F : Type*} [Field F]

/-- probability that `i` beats `j` when the relation `R` says who is better -/
def relProb (p : F) (R : Fin K → Fin K → Prop) [DecidableRel R] (i j : Fin K) : F :=
  if R i j then p else 1 - p

/-- probability of a path when `R` says who is better -/
def relPath (p : F) (R : Fin K → Fin K → Prop) [DecidableRel R] :
    {n : ℕ} → Strategy K α n → (Fin n → Bool) → F
  | _, .leaf _, _ => 1
  | _, .game i j _ a b, ω =>
      if ω 0 then relProb p R i j * relPath p R a (Fin.tail ω)
      else relProb p R j i * relPath p R b (Fin.tail ω)

/-- likelihood of win counts `w` -/
def relLik (p : F) (R : Fin K → Fin K → Prop) [DecidableRel R] (w : Wins K) : F :=
  ∏ a, ∏ b, relProb p R a b ^ w a b

lemma relLik_addWin (p : F) (R : Fin K → Fin K → Prop) [DecidableRel R] (w : Wins K) (i j : Fin K) :
    relLik p R (addWin w i j) = relLik p R w * relProb p R i j := by
  have h : ∀ a b, relProb p R a b ^ (addWin w i j a b)
      = relProb p R a b ^ w a b * (if a = i then (if b = j then relProb p R a b else 1) else 1) := by
    intro a b
    unfold addWin
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, pow_succ]
  simp only [relLik, h, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

theorem relLik_finWins (p : F) (R : Fin K → Fin K → Prop) [DecidableRel R] :
    ∀ {n : ℕ} (t : Strategy K α n) (w : Wins K) (ω : Fin n → Bool),
      relLik p R (finWins t w ω) = relLik p R w * relPath p R t ω := by
  intro n t
  induction t with
  | leaf g => intro w ω; simp [finWins, relPath]
  | @game n i j h a b iha ihb =>
    intro w ω
    by_cases h0 : ω 0 = true
    · simp only [finWins, relPath, h0, ite_true, iha, relLik_addWin]; ring
    · simp only [finWins, relPath, h0, Bool.false_eq_true, ite_false, ihb, relLik_addWin]; ring

lemma pathProb_eq_relPath (p : F) (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (ω : Fin n → Bool),
      pathProb p σ t ω = relPath p (Better σ) t ω := by
  intro n t
  induction t with
  | leaf g => intro ω; rfl
  | @game n i j h a b iha ihb =>
    intro ω; simp only [pathProb, relPath, iha, ihb]; rfl

end rel

/-! ## Three players: the duel factorisation -/

variable {F : Type*} [Field F]

/-- `L(i,j) = p^(wins of i over j) q^(wins of j over i)`: likelihood of "`i` above `j`" in duel `{i,j}` -/
def duelL (p : F) (w : Wins 3) (i j : Fin 3) : F := p ^ w i j * (1 - p) ^ w j i

/-- the likelihood of three-player win counts factorises over the three duels -/
lemma relLik_three (p : F) (R : Fin 3 → Fin 3 → Prop) [DecidableRel R]
    (hR : ∀ i j : Fin 3, i ≠ j → (R j i ↔ ¬ R i j)) (w : Wins 3) (hw : ∀ a, w a a = 0) :
    relLik p R w = (if R 0 1 then duelL p w 0 1 else duelL p w 1 0) *
      (if R 0 2 then duelL p w 0 2 else duelL p w 2 0) *
      (if R 1 2 then duelL p w 1 2 else duelL p w 2 1) := by
  have h10 := hR 0 1 (by decide)
  have h20 := hR 0 2 (by decide)
  have h21 := hR 1 2 (by decide)
  simp only [relLik, Fin.prod_univ_three, hw, pow_zero, one_mul, mul_one, relProb, duelL]
  by_cases a : R 0 1 <;> by_cases b : R 0 2 <;> by_cases c : R 1 2 <;>
    simp only [a, b, c, h10, h20, h21, ite_true, ite_false, not_true_eq_false, not_false_eq_true] <;>
    ring

/-- duel configurations `(AB, AC, BC)`: `true` iff the lower-indexed player is better in that duel -/
abbrev Cfg := Bool × Bool × Bool

/-- who is better according to a configuration -/
def dBetter (o : Cfg) (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1 ∧ o.1 = true) ∨ (i = 1 ∧ j = 0 ∧ o.1 = false) ∨
  (i = 0 ∧ j = 2 ∧ o.2.1 = true) ∨ (i = 2 ∧ j = 0 ∧ o.2.1 = false) ∨
  (i = 1 ∧ j = 2 ∧ o.2.2 = true) ∨ (i = 2 ∧ j = 1 ∧ o.2.2 = false)

instance (o : Cfg) : DecidableRel (dBetter o) := fun i j => by unfold dBetter; infer_instance

lemma dBetter_swap : ∀ (o : Cfg) (i j : Fin 3), i ≠ j → (dBetter o j i ↔ ¬ dBetter o i j) := by
  decide

/-- duel model: probability of the path `ω` given the configuration `o` -/
def duelPath (p : F) (o : Cfg) {α : Type} {n : ℕ} (t : Strategy 3 α n) (ω : Fin n → Bool) : F :=
  relPath p (dBetter o) t ω

/-- duel model: the guess `y` is correct iff `y` is favoured in both of its duels -/
def CorrectD (y : Fin 3) (o : Cfg) : Prop := ∀ z, z ≠ y → dBetter o y z

instance (y : Fin 3) (o : Cfg) : Decidable (CorrectD y o) := by unfold CorrectD; infer_instance

/-- duel model: success probability (uniform prior over the 8 configurations) -/
def successD (p : F) {N : ℕ} (t : Strategy 3 (Fin 3) N) : F :=
  (1 / 8) * ∑ o : Cfg, ∑ ω, if CorrectD (t.leafGuess ω) o then duelPath p o t ω else 0

/-- duel model: marginal probability of the result sequence `ω` -/
def PD (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) : F :=
  (1 / 8) * ∑ o : Cfg, duelPath p o t ω

/-- duel model: posterior probability that `i` is favoured in the duel `{i,j}` -/
def piD (p : F) {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (i j : Fin 3) : F :=
  (∑ o : Cfg, if dBetter o i j then duelPath p o t ω else 0) / ∑ o : Cfg, duelPath p o t ω

/-- shorthand `Z_ij = L(i,j) + L(j,i)` -/
def Zd (p : F) (w : Wins 3) (i j : Fin 3) : F := duelL p w i j + duelL p w j i

lemma Zd_comm (p : F) (w : Wins 3) (i j : Fin 3) : Zd p w j i = Zd p w i j := by
  unfold Zd; ring

/-- the posterior `π_ij = L(i,j)/(L(i,j) + L(j,i))` from the path's win counts -/
def piW (p : F) (w : Wins 3) (i j : Fin 3) : F := duelL p w i j / Zd p w i j

section

variable {α : Type} {N : ℕ} (p : F) (t : Strategy 3 α N) (ω : Fin N → Bool)

/-- the path's win counts (from no games) -/
def W (t : Strategy 3 α N) (ω : Fin N → Bool) : Wins 3 := finWins t (fun _ _ => 0) ω

lemma W_diag : ∀ a, W t ω a a = 0 := finWins_diag t _ (fun _ => rfl) ω

lemma relPath_eq_lik (R : Fin 3 → Fin 3 → Prop) [DecidableRel R] :
    relPath p R t ω = relLik p R (W t ω) := by
  rw [W, relLik_finWins]; simp [relLik]

lemma duelPath_eq (o : Cfg) : duelPath p o t ω =
    (if o.1 then duelL p (W t ω) 0 1 else duelL p (W t ω) 1 0) *
    (if o.2.1 then duelL p (W t ω) 0 2 else duelL p (W t ω) 2 0) *
    (if o.2.2 then duelL p (W t ω) 1 2 else duelL p (W t ω) 2 1) := by
  rw [duelPath, relPath_eq_lik, relLik_three p (dBetter o) (dBetter_swap o) _ (W_diag t ω)]
  rcases o with ⟨_ | _, _ | _, _ | _⟩ <;> simp [dBetter]

lemma pathProb_three (σ : Ord3) : pathProb p σ t ω =
    (if Better σ 0 1 then duelL p (W t ω) 0 1 else duelL p (W t ω) 1 0) *
    (if Better σ 0 2 then duelL p (W t ω) 0 2 else duelL p (W t ω) 2 0) *
    (if Better σ 1 2 then duelL p (W t ω) 1 2 else duelL p (W t ω) 2 1) := by
  rw [pathProb_eq_relPath, relPath_eq_lik,
    relLik_three p (Better σ) (fun i j h => better_swap σ h) _ (W_diag t ω)]

end

lemma better_table :
    (Better o1 0 1 ∧ Better o1 0 2 ∧ Better o1 1 2) ∧ (Better o2 0 1 ∧ Better o2 0 2 ∧ ¬ Better o2 1 2) ∧
    (¬ Better o3 0 1 ∧ Better o3 0 2 ∧ Better o3 1 2) ∧ (¬ Better r1 0 1 ∧ ¬ Better r1 0 2 ∧ ¬ Better r1 1 2) ∧
    (¬ Better r2 0 1 ∧ ¬ Better r2 0 2 ∧ Better r2 1 2) ∧ (Better r3 0 1 ∧ ¬ Better r3 0 2 ∧ ¬ Better r3 1 2) := by
  decide

lemma univ_ord3 : (univ : Finset Ord3) = {o1, o2, o3, r1, r2, r3} := by decide

section

variable {α : Type} {N : ℕ} (p : F) (t : Strategy 3 α N) (ω : Fin N → Bool)

/-- `Σ_{σ : y on top} P(ω|σ) = L(y,z) L(y,v) Z_zv` (the two orders with `y` on top differ only on the
duel of the other two players) -/
theorem postW_three (y : Fin 3) : postW p t ω y =
    match y with
    | 0 => duelL p (W t ω) 0 1 * duelL p (W t ω) 0 2 * Zd p (W t ω) 1 2
    | 1 => duelL p (W t ω) 1 0 * duelL p (W t ω) 1 2 * Zd p (W t ω) 0 2
    | 2 => duelL p (W t ω) 2 0 * duelL p (W t ω) 2 1 * Zd p (W t ω) 0 1 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩⟩ := better_table
  rw [postW_eq]
  fin_cases y <;> simp only [top1, top2, pathProb_three, Zd, Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3,
    ite_true, ite_false, not_false_eq_true] <;> ring

/-- the total likelihood: all eight orientations minus the two cyclic ones -/
theorem sum_pathProb_three : ∑ σ : Ord3, pathProb p σ t ω =
    Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2 -
      (duelL p (W t ω) 0 1 * duelL p (W t ω) 1 2 * duelL p (W t ω) 2 0 +
       duelL p (W t ω) 1 0 * duelL p (W t ω) 2 1 * duelL p (W t ω) 0 2) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩⟩ := better_table
  rw [univ_ord3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pathProb_three, Zd, a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3,
    ite_true, ite_false]
  ring

/-- duel model: total weight `Σ_o P(ω | o) = Z_AB Z_AC Z_BC` -/
theorem sum_duelPath : ∑ o : Cfg, duelPath p o t ω =
    Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, duelPath_eq, ite_true, Bool.false_eq_true,
    ite_false, Zd]
  ring

/-- duel model: weight of "`i` favoured in duel `{i,j}`" -/
theorem sum_duelPath_better (i j : Fin 3) (h : i ≠ j) :
    (∑ o : Cfg, if dBetter o i j then duelPath p o t ω else 0) =
      duelL p (W t ω) i j * (Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2) / Zd p (W t ω) i j ∨
    Zd p (W t ω) i j = 0 := by
  by_cases hz : Zd p (W t ω) i j = 0
  · right; exact hz
  left
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, duelPath_eq]
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h <;>
    simp [dBetter, Zd] at hz ⊢ <;> field_simp <;> ring

/-- duel model: weight of "`y` favoured in both of its duels" -/
theorem sum_duelPath_correct (y : Fin 3) :
    (∑ o : Cfg, if CorrectD y o then duelPath p o t ω else 0) = postW p t ω y := by
  rw [postW_three]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, duelPath_eq]
  fin_cases y <;> simp [CorrectD, dBetter, Fin.forall_fin_succ, Zd] <;> ring

end

/-! ## Statements -/

variable [LinearOrder F] [IsStrictOrderedRing F]

section

variable {α : Type} {N : ℕ} (p : F) (hp0 : 0 < p) (hp1 : p < 1) (t : Strategy 3 α N)
  (ω : Fin N → Bool)
include hp0 hp1

lemma duelL_pos (i j : Fin 3) : 0 < duelL p (W t ω) i j := by
  unfold duelL; have : 0 < 1 - p := by linarith
  positivity

lemma Zd_pos (i j : Fin 3) : 0 < Zd p (W t ω) i j := by
  unfold Zd; have := duelL_pos p hp0 hp1 t ω i j; have := duelL_pos p hp0 hp1 t ω j i; linarith

/-- **Independent duels.** In the duel model the posterior of duel `{i,j}` is
`π_ij = L(i,j)/(L(i,j) + L(j,i))` (the duels are independent a posteriori), and the posterior that `y`
is favoured in both of its duels `{y,z}`, `{y,v}` is the product `π_yz π_yv`. -/
theorem duel_posterior (i j : Fin 3) (h : i ≠ j) :
    piD p t ω i j = piW p (W t ω) i j ∧
    ∀ y z v : Fin 3, z ≠ y → v ≠ y → z ≠ v →
      (∑ o : Cfg, if CorrectD y o then duelPath p o t ω else 0) / (∑ o : Cfg, duelPath p o t ω) =
        piW p (W t ω) y z * piW p (W t ω) y v := by
  have hz01 := Zd_pos p hp0 hp1 t ω 0 1
  have hz02 := Zd_pos p hp0 hp1 t ω 0 2
  have hz12 := Zd_pos p hp0 hp1 t ω 1 2
  constructor
  · unfold piD piW
    rw [sum_duelPath]
    rcases sum_duelPath_better p t ω i j h with e | e
    · rw [e]
      have hij := (Zd_pos p hp0 hp1 t ω i j).ne'
      have hT : Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2 ≠ 0 := by positivity
      field_simp
    · exact absurd e (Zd_pos p hp0 hp1 t ω i j).ne'
  · intro y z v hz hv hzv
    rw [sum_duelPath_correct, sum_duelPath, postW_three]
    unfold piW
    have n01 := hz01.ne'
    have n02 := hz02.ne'
    have n12 := hz12.ne'
    fin_cases y <;> fin_cases z <;> fin_cases v <;> simp at hz hv hzv ⊢ <;>
      (try simp only [Zd_comm p (W t ω) 0 1, Zd_comm p (W t ω) 0 2, Zd_comm p (W t ω) 1 2]) <;>
      field_simp <;> ring

/-- **T2 Lemma 1 (shared model).** For every strategy, path `ω` and distinct players `y, z, v`:
`P(y best | ω) = π_yz π_yv / (1 - P(cycle))`, `P(cycle) = π_AB π_BC π_CA + π_BA π_CB π_AC`,
with `π` the duel posteriors `piW` of the path's win counts; `P(y best | ω) = postW y / Σ_σ P(ω|σ)`
exactly as in `successW`. -/
theorem lemma1 (y z v : Fin 3) (hz : z ≠ y) (hv : v ≠ y) (hzv : z ≠ v) :
    postW p t ω y / ∑ σ : Ord3, pathProb p σ t ω =
      piW p (W t ω) y z * piW p (W t ω) y v /
        (1 - (piW p (W t ω) 0 1 * piW p (W t ω) 1 2 * piW p (W t ω) 2 0 +
              piW p (W t ω) 1 0 * piW p (W t ω) 2 1 * piW p (W t ω) 0 2)) := by
  have l01 := duelL_pos p hp0 hp1 t ω 0 1
  have l10 := duelL_pos p hp0 hp1 t ω 1 0
  have l02 := duelL_pos p hp0 hp1 t ω 0 2
  have l20 := duelL_pos p hp0 hp1 t ω 2 0
  have l12 := duelL_pos p hp0 hp1 t ω 1 2
  have l21 := duelL_pos p hp0 hp1 t ω 2 1
  have z01 := Zd_pos p hp0 hp1 t ω 0 1
  have z02 := Zd_pos p hp0 hp1 t ω 0 2
  have z12 := Zd_pos p hp0 hp1 t ω 1 2
  set T := Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2 -
      (duelL p (W t ω) 0 1 * duelL p (W t ω) 1 2 * duelL p (W t ω) 2 0 +
       duelL p (W t ω) 1 0 * duelL p (W t ω) 2 1 * duelL p (W t ω) 0 2) with hTdef
  have hT6 : T = duelL p (W t ω) 0 1 * duelL p (W t ω) 0 2 * duelL p (W t ω) 1 2 +
      duelL p (W t ω) 0 1 * duelL p (W t ω) 0 2 * duelL p (W t ω) 2 1 +
      duelL p (W t ω) 0 1 * duelL p (W t ω) 2 0 * duelL p (W t ω) 2 1 +
      duelL p (W t ω) 1 0 * duelL p (W t ω) 0 2 * duelL p (W t ω) 1 2 +
      duelL p (W t ω) 1 0 * duelL p (W t ω) 2 0 * duelL p (W t ω) 1 2 +
      duelL p (W t ω) 1 0 * duelL p (W t ω) 2 0 * duelL p (W t ω) 2 1 := by
    rw [hTdef]; unfold Zd; ring
  have hTpos : 0 < T := by rw [hT6]; positivity
  have hden : 1 - (piW p (W t ω) 0 1 * piW p (W t ω) 1 2 * piW p (W t ω) 2 0 +
      piW p (W t ω) 1 0 * piW p (W t ω) 2 1 * piW p (W t ω) 0 2) =
      T / (Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2) := by
    rw [hTdef]; unfold piW
    simp only [Zd_comm p (W t ω) 0 1, Zd_comm p (W t ω) 0 2, Zd_comm p (W t ω) 1 2]
    field_simp
  rw [postW_three, sum_pathProb_three, ← hTdef, hden]
  unfold piW
  have n01 := z01.ne'
  have n02 := z02.ne'
  have n12 := z12.ne'
  have nT := hTpos.ne'
  fin_cases y <;> fin_cases z <;> fin_cases v <;> simp at hz hv hzv ⊢ <;>
    (try simp only [Zd_comm p (W t ω) 0 1, Zd_comm p (W t ω) 0 2, Zd_comm p (W t ω) 1 2]) <;>
    field_simp <;> ring

end

/-- `σ(d) = x^d/(1 + x^d)` -/
def sig (x : F) (d : ℤ) : F := x ^ d / (1 + x ^ d)

/-- `π_ij = σ(d_ij)` with `x = p/q` and `d_ij` = wins of `i` over `j` minus wins of `j` over `i` -/
theorem piW_eq_sig (p : F) (hp0 : 0 < p) (hp1 : p < 1) (w : Wins 3) (i j : Fin 3) :
    piW p w i j = sig (p / (1 - p)) ((w i j : ℤ) - w j i) := by
  have hq : 0 < 1 - p := by linarith
  have hx : 0 < p / (1 - p) := div_pos hp0 hq
  unfold piW Zd duelL sig
  rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast, div_pow, div_pow]
  have h1 : 0 < p ^ w j i := pow_pos hp0 _
  have h2 : 0 < (1 - p) ^ w j i := pow_pos hq _
  have h3 : 0 < (1 - p) ^ w i j := pow_pos hq _
  have h4 : 0 < p ^ w i j := pow_pos hp0 _
  field_simp
  ring

section cor

variable (p : F) (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

/-- `Σ_ω PD(ω) π_gz π_gv` form of the duel success -/
lemma successD_eq {N : ℕ} (t : Strategy 3 (Fin 3) N) :
    successD p t = (1 / 8) * ∑ ω, postW p t ω (t.leafGuess ω) := by
  unfold successD
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  exact sum_duelPath_correct p t ω _

/-- **Corollary 1 (strategy form).** For every strategy and every `p ∈ (0,1)`:
`successW p t = (4/3) · successD p t` (shared model vs. the independent-duel model). -/
theorem successW_eq_duel {N : ℕ} (t : Strategy 3 (Fin 3) N) :
    successW p t = (4 / 3) * successD p t := by
  rw [successW_eq, successD_eq p hp0 hp1]
  norm_num [Nat.factorial]
  ring

/-- `max_y π_yz π_yv`: the best duel-model posterior of a winner -/
def bestProd {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) : F :=
  max (max (piW p (W t ω) 0 1 * piW p (W t ω) 0 2) (piW p (W t ω) 1 0 * piW p (W t ω) 1 2))
    (piW p (W t ω) 2 0 * piW p (W t ω) 2 1)

/-- `E_D[max_y π_yz π_yv]` for the games of `t` (guesses of `t` are ignored) -/
def duelVal {α : Type} {N : ℕ} (t : Strategy 3 α N) : F := ∑ ω, PD p t ω * bestProd p t ω

omit hp0 hp1 in
lemma PD_eq {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) :
    PD p t ω = (1 / 8) * (Zd p (W t ω) 0 1 * Zd p (W t ω) 0 2 * Zd p (W t ω) 1 2) := by
  rw [PD, sum_duelPath]

lemma PD_mul_pi {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) (y : Fin 3) :
    PD p t ω * (match y with
      | 0 => piW p (W t ω) 0 1 * piW p (W t ω) 0 2
      | 1 => piW p (W t ω) 1 0 * piW p (W t ω) 1 2
      | 2 => piW p (W t ω) 2 0 * piW p (W t ω) 2 1) = (1 / 8) * postW p t ω y := by
  have z01 := Zd_pos p hp0 hp1 t ω 0 1
  have z02 := Zd_pos p hp0 hp1 t ω 0 2
  have z12 := Zd_pos p hp0 hp1 t ω 1 2
  rw [PD_eq, postW_three]
  unfold piW
  have n01 := z01.ne'
  have n02 := z02.ne'
  have n12 := z12.ne'
  fin_cases y <;>
    (try simp only [Zd_comm p (W t ω) 0 1, Zd_comm p (W t ω) 0 2, Zd_comm p (W t ω) 1 2]) <;>
    field_simp <;> ring

/-- the best leaf contribution equals `8 · PD · max_y π π` -/
lemma max_postW_eq {α : Type} {N : ℕ} (t : Strategy 3 α N) (ω : Fin N → Bool) :
    max (max (postW p t ω 0) (postW p t ω 1)) (postW p t ω 2) = 8 * (PD p t ω * bestProd p t ω) := by
  have h0 := PD_mul_pi p hp0 hp1 t ω 0
  have h1 := PD_mul_pi p hp0 hp1 t ω 1
  have h2 := PD_mul_pi p hp0 hp1 t ω 2
  simp only at h0 h1 h2
  have hPD : 0 ≤ PD p t ω := by
    rw [PD_eq]; have := Zd_pos p hp0 hp1 t ω 0 1; have := Zd_pos p hp0 hp1 t ω 0 2
    have := Zd_pos p hp0 hp1 t ω 1 2; positivity
  unfold bestProd
  rw [mul_max_of_nonneg _ _ hPD, mul_max_of_nonneg _ _ hPD, h0, h1, h2]
  simp only [mul_max_of_nonneg _ _ (by norm_num : (0 : F) ≤ 8)]
  ring_nf

/-- **Corollary 1 (T2): `P_W(3,N) = (4/3) max_t E_D[max_y π_yz π_yv]`.** For every `p ∈ (0,1)` and `N`,
`v` is the optimal winner success probability (shared model) iff `v` is `4/3` times the maximum over
all horizon-`N` game trees of the duel-model expectation of `max_y π_yz π_yv`. -/
theorem w3_duel_reduction (N : ℕ) (v : F) :
    IsOptimalW p 3 N v ↔
      (∀ t : Strategy 3 (Fin 3) N, (4 / 3) * duelVal p t ≤ v) ∧
      ∃ t : Strategy 3 (Fin 3) N, (4 / 3) * duelVal p t = v := by
  let mx : Strategy 3 (Fin 3) N → (Fin N → Bool) → F := fun t ω =>
    max (max (postW p t ω 0) (postW p t ω 1)) (postW p t ω 2)
  have hB : ∀ t : Strategy 3 (Fin 3) N, (4 / 3) * duelVal p t = (1 / 6) * ∑ ω, mx t ω := by
    intro t
    have : ∀ ω, PD p t ω * bestProd p t ω = (1 / 8) * mx t ω := by
      intro ω; simp only [mx]; rw [max_postW_eq p hp0 hp1 t ω]; ring
    rw [duelVal, Finset.sum_congr rfl (fun ω _ => this ω), ← Finset.mul_sum]; ring
  have hle : ∀ t : Strategy 3 (Fin 3) N, successW p t ≤ (1 / 6) * ∑ ω, mx t ω := by
    intro t
    rw [successW_eq]
    norm_num [Nat.factorial]
    apply Finset.sum_le_sum
    intro ω _
    simp only [mx]
    generalize t.leafGuess ω = g
    fin_cases g <;> simp
  have hatt : ∀ t : Strategy 3 (Fin 3) N, ∃ t' : Strategy 3 (Fin 3) N,
      successW p t' = (1 / 6) * ∑ ω, mx t ω ∧ ∀ ω, mx t' ω = mx t ω := by
    intro t
    let g : (Fin N → Bool) → Fin 3 := fun ω =>
      if postW p t ω 1 ≤ postW p t ω 0 ∧ postW p t ω 2 ≤ postW p t ω 0 then 0
      else if postW p t ω 2 ≤ postW p t ω 1 then 1 else 2
    have hg : ∀ ω, postW p t ω (g ω) = mx t ω := by
      intro ω; simp only [g, mx]
      split_ifs with h1 h2
      · rw [max_eq_left h1.1, max_eq_left h1.2]
      · push Not at h1
        by_cases h3 : postW p t ω 1 ≤ postW p t ω 0
        · have := h1 h3; linarith
        · push Not at h3
          rw [max_eq_right h3.le, max_eq_left h2]
      · push Not at h1 h2
        rw [max_eq_right]
        rcases le_total (postW p t ω 0) (postW p t ω 1) with h | h
        · rw [max_eq_right h]; exact h2.le
        · rw [max_eq_left h]
          by_contra hc; push Not at hc
          have := h1 h; linarith
    refine ⟨t.withGuess g, ?_, fun ω => by simp only [mx, postW_withGuess]⟩
    rw [successW_withGuess]
    norm_num [Nat.factorial]
    exact Finset.sum_congr rfl (fun ω _ => hg ω)
  constructor
  · rintro ⟨hub, t₀, ht₀⟩
    have h1 : ∀ t : Strategy 3 (Fin 3) N, (4 / 3) * duelVal p t ≤ v := by
      intro t
      obtain ⟨t', ht', -⟩ := hatt t
      rw [hB, ← ht']; exact hub t'
    refine ⟨h1, t₀, le_antisymm (h1 t₀) ?_⟩
    rw [hB, ← ht₀]; exact hle t₀
  · rintro ⟨h1, t₁, ht₁⟩
    refine ⟨fun t => (hle t).trans (by rw [← hB]; exact h1 t), ?_⟩
    obtain ⟨t', ht', -⟩ := hatt t₁
    exact ⟨t', by show successW p t' = v; rw [ht', ← hB, ht₁]⟩

end cor

end MM33P2
