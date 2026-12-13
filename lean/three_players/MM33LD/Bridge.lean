import MM33LD.True
import NoisyTournaments.Defs

/-!
# K = 3: from the shared model (`NoisyTournaments.Defs`) to the coordinates

Players `A = 0`, `B = 1`, `C = 2`; an order `σ : Equiv.Perm (Fin 3)` maps a player to its rank.
For a state `w`, `Sv σ w` is the `S`-value of `σ`: the number of games consistent with `σ` minus
the number inconsistent with it (so `P(results | σ) = p^((t+S)/2) q^((t-S)/2)` after `t` games).
-/

namespace MM33K3

open Finset NoisyTournament

abbrev Ord3 := Equiv.Perm (Fin 3)

/-- reference orders (player ↦ rank) -/
def o1 : Ord3 := 1                                -- A > B > C
def o2 : Ord3 := Equiv.swap 1 2                   -- A > C > B
def o3 : Ord3 := Equiv.swap 0 1                   -- B > A > C
def r1 : Ord3 := Equiv.swap 0 2                   -- C > B > A  (reverse of o1)
def r2 : Ord3 := Equiv.swap 0 1 * Equiv.swap 0 2  -- B > C > A  (reverse of o2)
def r3 : Ord3 := Equiv.swap 0 2 * Equiv.swap 0 1  -- C > A > B  (reverse of o3)

lemma orders_check :
    (o1 0, o1 1, o1 2) = (0, 1, 2) ∧ (o2 0, o2 1, o2 2) = (0, 2, 1) ∧
    (o3 0, o3 1, o3 2) = (1, 0, 2) ∧ (r1 0, r1 1, r1 2) = (2, 1, 0) ∧
    (r2 0, r2 1, r2 2) = (2, 0, 1) ∧ (r3 0, r3 1, r3 2) = (1, 2, 0) := by decide

def ka (σ : Ord3) : ℤ := if σ = o1 then 1 else if σ = r1 then -1 else 0
def kb (σ : Ord3) : ℤ := if σ = o2 then 1 else if σ = r2 then -1 else 0
def kc (σ : Ord3) : ℤ := if σ = o3 then 1 else if σ = r3 then -1 else 0

/-- `S`-value of the order `σ` at state `w` -/
def Sv (σ : Ord3) (w : V3) : ℤ := ka σ * w.a + kb σ * w.b + kc σ * w.c

lemma v3_neg_neg (u : V3) : - -u = u := by ext <;> simp

lemma Sv_add (σ : Ord3) (u v : V3) : Sv σ (u + v) = Sv σ u + Sv σ v := by
  simp only [Sv, V3.add_a, V3.add_b, V3.add_c]; ring

lemma Sv_zero (σ : Ord3) : Sv σ 0 = 0 := by simp [Sv]

/-- the state change when `i` beats `j` -/
def res (i j : Fin 3) : V3 :=
  ⟨if Better o1 i j then 1 else -1, if Better o2 i j then 1 else -1,
    if Better o3 i j then 1 else -1⟩

lemma Sv_res : ∀ σ : Ord3, ∀ i j : Fin 3, i ≠ j →
    Sv σ (res i j) = if Better σ i j then 1 else -1 := by decide

lemma res_swap : ∀ i j : Fin 3, i ≠ j → res j i = -res i j := by decide

lemma res_game : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, res i j = (tg k).v ∨ res i j = -(tg k).v := by
  decide

lemma tg_res : (tg 0).v = res 0 2 ∧ (tg 1).v = res 0 1 ∧ (tg 2).v = res 1 2 := by decide

lemma par_add_res {w : V3} (hw : Par w) (i j : Fin 3) (h : i ≠ j) : Par (w + res i j) := by
  obtain ⟨k, hk | hk⟩ := res_game i j h
  · rw [hk]; exact par_add_sg hw _
  · rw [hk, v3_add_neg]; exact par_sub_sg hw _

lemma kappa_cases : ∀ σ : Ord3, (ka σ, kb σ, kc σ) = (1, 0, 0) ∨ (ka σ, kb σ, kc σ) = (-1, 0, 0) ∨
    (ka σ, kb σ, kc σ) = (0, 1, 0) ∨ (ka σ, kb σ, kc σ) = (0, -1, 0) ∨
    (ka σ, kb σ, kc σ) = (0, 0, 1) ∨ (ka σ, kb σ, kc σ) = (0, 0, -1) := by decide

lemma Sv_le_top (σ : Ord3) (w : V3) : Sv σ w ≤ top w := by
  rcases kappa_cases σ with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    simp only [Sv, h.1, h.2.1, h.2.2, top, max3, iabs] <;> omega

lemma kappa_o : (ka o1, kb o1, kc o1) = (1, 0, 0) ∧ (ka r1, kb r1, kc r1) = (-1, 0, 0) ∧
    (ka o2, kb o2, kc o2) = (0, 1, 0) ∧ (ka r2, kb r2, kc r2) = (0, -1, 0) ∧
    (ka o3, kb o3, kc o3) = (0, 0, 1) ∧ (ka r3, kb r3, kc r3) = (0, 0, -1) := by decide

lemma Sv_o (w : V3) : Sv o1 w = w.a ∧ Sv r1 w = -w.a ∧ Sv o2 w = w.b ∧ Sv r2 w = -w.b ∧
    Sv o3 w = w.c ∧ Sv r3 w = -w.c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kappa_o
  simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
  simp only [Sv, h1, h2, h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- a maximum-likelihood order at state `w` -/
def mle (w : V3) : Ord3 :=
  if Sv o1 w = top w then o1 else if Sv r1 w = top w then r1 else
  if Sv o2 w = top w then o2 else if Sv r2 w = top w then r2 else
  if Sv o3 w = top w then o3 else r3

lemma Sv_mle (w : V3) : Sv (mle w) w = top w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Sv_o w
  unfold mle
  split_ifs with e1 e2 e3 e4 e5
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · rw [h6]; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; rw [h4] at e4; rw [h5] at e5
    simp only [top, max3, iabs] at *; omega

lemma exists_Sv_top (w : V3) : ∃ σ, Sv σ w = top w := ⟨mle w, Sv_mle w⟩

/-! ### the order-based margin of a game -/

/-- the best `S`-value among the orders that rank `i` above `j` -/
def sideTop (w : V3) (i j : Fin 3) : ℤ :=
  max3 ((res i j).a * w.a) ((res i j).b * w.b) ((res i j).c * w.c)

/-- the orders ranking `i` above `j` have exactly these `S`-values: every such order has
`S ≤ sideTop`, and one attains it -/
lemma side_kappa : ∀ σ : Ord3, ∀ i j : Fin 3, i ≠ j → Better σ i j →
    (ka σ ≠ 0 → ka σ = (res i j).a) ∧ (kb σ ≠ 0 → kb σ = (res i j).b) ∧
    (kc σ ≠ 0 → kc σ = (res i j).c) := by decide

lemma side_orders : ∀ i j : Fin 3, i ≠ j →
    (Better o1 i j ∨ Better r1 i j) ∧ (Better o2 i j ∨ Better r2 i j) ∧
    (Better o3 i j ∨ Better r3 i j) := by decide

lemma res_entries : ∀ i j : Fin 3, i ≠ j →
    (Better o1 i j → (res i j).a = 1) ∧ (Better r1 i j → (res i j).a = -1) ∧
    (Better o2 i j → (res i j).b = 1) ∧ (Better r2 i j → (res i j).b = -1) ∧
    (Better o3 i j → (res i j).c = 1) ∧ (Better r3 i j → (res i j).c = -1) := by decide

theorem sideTop_spec (w : V3) (i j : Fin 3) (h : i ≠ j) :
    (∀ σ : Ord3, Better σ i j → Sv σ w ≤ sideTop w i j) ∧
    ∃ σ : Ord3, Better σ i j ∧ Sv σ w = sideTop w i j := by
  constructor
  · intro σ hσ
    obtain ⟨ha, hb, hc⟩ := side_kappa σ i j h hσ
    rcases kappa_cases σ with e | e | e | e | e | e <;> simp only [Prod.mk.injEq] at e <;>
      simp only [Sv, sideTop, max3, e.1, e.2.1, e.2.2] at ha hb hc ⊢
    · have := ha (by norm_num); rw [← this]; omega
    · have := ha (by norm_num); rw [← this]; omega
    · have := hb (by norm_num); rw [← this]; omega
    · have := hb (by norm_num); rw [← this]; omega
    · have := hc (by norm_num); rw [← this]; omega
    · have := hc (by norm_num); rw [← this]; omega
  · obtain ⟨s1, s2, s3⟩ := side_orders i j h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := res_entries i j h
    obtain ⟨v1, v2, v3, v4, v5, v6⟩ := Sv_o w
    have hmax : sideTop w i j = (res i j).a * w.a ∨ sideTop w i j = (res i j).b * w.b ∨
        sideTop w i j = (res i j).c * w.c := by simp only [sideTop, max3]; omega
    rcases hmax with hm | hm | hm
    · rcases s1 with s | s
      · exact ⟨o1, s, by rw [hm, v1, e1 s]; ring⟩
      · exact ⟨r1, s, by rw [hm, v2, e2 s]; ring⟩
    · rcases s2 with s | s
      · exact ⟨o2, s, by rw [hm, v3, e3 s]; ring⟩
      · exact ⟨r2, s, by rw [hm, v4, e4 s]; ring⟩
    · rcases s3 with s | s
      · exact ⟨o3, s, by rw [hm, v5, e5 s]; ring⟩
      · exact ⟨r3, s, by rw [hm, v6, e6 s]; ring⟩

/-- **Margin of the game `{i, j}`** at state `w` (in `S`-units, i.e. twice the upset count):
the absolute difference between the best `S`-value among orders ranking `i` above `j` and the
best among orders ranking `j` above `i`. It is `0` iff two maximum-likelihood orders disagree on
the game; otherwise it is twice the upset gap between the leading order and the best order on the
other side of the game. -/
def marginO (w : V3) (i j : Fin 3) : ℤ := iabs (sideTop w i j - sideTop w j i)

lemma marginO_eq (w : V3) (i j : Fin 3) (h : i ≠ j) : marginO w i j = margin w (res i j) := by
  have hs := res_swap i j h
  simp only [marginO, sideTop, margin, hs, V3.neg_a, V3.neg_b, V3.neg_c, neg_mul, max3, min3,
    iabs]
  omega

/-! ### success probability as a weighted path sum -/

variable {F : Type*} [Field F]

/-- `Σ_ω P(ω | σ) [guess at ω = σ]` -/
def G (p : F) (σ : Ord3) {n : ℕ} (t : Strategy 3 Ord3 n) : F :=
  ∑ ω : Fin n → Bool, if RankCorrect (t.leafGuess ω) σ then pathProb p σ t ω else 0

lemma sum_paths {n : ℕ} (f : (Fin (n + 1) → Bool) → F) :
    ∑ ω, f ω = ∑ ω, f (Fin.cons true ω) + ∑ ω, f (Fin.cons false ω) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma G_leaf (p : F) (σ g : Ord3) : G p σ (Strategy.leaf (K := 3) g) = if g = σ then 1 else 0 := by
  unfold G
  by_cases hg : g = σ <;> simp [hg, Strategy.leafGuess, pathProb, RankCorrect]

lemma G_game (p : F) (σ : Ord3) {n : ℕ} (i j : Fin 3) (h : i ≠ j) (a b : Strategy 3 Ord3 n) :
    G p σ (Strategy.game i j h a b) = winProb p σ i j * G p σ a + winProb p σ j i * G p σ b := by
  unfold G
  rw [sum_paths]
  simp only [Strategy.leafGuess, pathProb, Fin.cons_zero, Fin.tail_cons, ite_true,
    Bool.false_eq_true, ite_false, Finset.mul_sum, mul_ite, mul_zero]

/-- weighted success sum `Σ_σ c σ · G σ t` -/
def H (p : F) (c : Ord3 → F) {n : ℕ} (t : Strategy 3 Ord3 n) : F := ∑ σ, c σ * G p σ t

lemma H_leaf (p : F) (c : Ord3 → F) (g : Ord3) : H p c (Strategy.leaf (K := 3) g) = c g := by
  simp [H, G_leaf]

lemma H_game (p : F) (c : Ord3 → F) {n : ℕ} (i j : Fin 3) (h : i ≠ j) (a b : Strategy 3 Ord3 n) :
    H p c (Strategy.game i j h a b) =
      H p (fun σ => c σ * winProb p σ i j) a + H p (fun σ => c σ * winProb p σ j i) b := by
  simp only [H, G_game, mul_add, Finset.sum_add_distrib, mul_assoc]

lemma successR_eq_H (p : F) {N : ℕ} (t : Strategy 3 Ord3 N) :
    successR p t = (6 : F)⁻¹ * H p (fun _ => 1) t := by
  simp only [successR, success, H, G, one_mul]
  norm_num [Nat.factorial]

/-! ### tree values on states -/

/-- total leaf payoff of a tree `t` started at state `w` -/
def TV {α : Type} (ψ : ℤ → F) : {n : ℕ} → V3 → Strategy 3 α n → F
  | _, w, .leaf _ => ψ (top w)
  | _, w, .game i j _ a b => TV ψ (w + res i j) a + TV ψ (w + res j i) b

/-- every leaf guess is a maximum-likelihood order -/
def IsMLE : {n : ℕ} → V3 → Strategy 3 Ord3 n → Prop
  | _, w, .leaf g => ∀ σ : Ord3, Sv σ w ≤ Sv g w
  | _, w, .game i j _ a b => IsMLE (w + res i j) a ∧ IsMLE (w + res j i) b

/-- every game played is a minimum-margin game (any tie-breaking) -/
def IsMM {α : Type} : {n : ℕ} → V3 → Strategy 3 α n → Prop
  | _, _, .leaf _ => True
  | _, w, .game i j _ a b => (∀ i' j' : Fin 3, i' ≠ j' → marginO w i j ≤ marginO w i' j') ∧
      IsMM (w + res i j) a ∧ IsMM (w + res j i) b

/-- leaf payoff for the success probability: `max_σ P(results | σ)` at horizon `M` -/
def ψN (p : F) (M : ℕ) (T : ℤ) : F := p ^ M * ((1 - p) / p) ^ (((M : ℤ) - T) / 2).toNat

variable [LinearOrder F] [IsStrictOrderedRing F]

lemma ψN_mono (p : F) (hp : 1 / 2 < p) (hp1 : p ≤ 1) (M : ℕ) : Monotone (ψN p M) := by
  intro T T' hT
  have hp0 : 0 < p := by linarith
  have r0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have r1 : (1 - p) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  unfold ψN
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp0.le _)
  apply pow_le_pow_of_le_one r0 r1
  apply Int.toNat_le_toNat
  omega

/-- weights `p^(agree) q^(disagree)` and the key one-game update -/
lemma weight_step (p : F) (a b : Ord3 → ℕ) (x y : Fin 3) :
    (fun σ => p ^ a σ * (1 - p) ^ b σ * winProb p σ x y) =
      fun σ => p ^ (a σ + if Better σ x y then 1 else 0) *
        (1 - p) ^ (b σ + if Better σ x y then 0 else 1) := by
  funext σ; unfold winProb; split_ifs <;> simp [pow_succ] <;> ring

theorem H_le_TV (p : F) (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∀ {n : ℕ} (t : Strategy 3 Ord3 n) (a b : Ord3 → ℕ) (w : V3) (t0 : ℕ),
      (∀ σ, a σ + b σ = t0) → (∀ σ, (a σ : ℤ) - b σ = Sv σ w) →
      H p (fun σ => p ^ a σ * (1 - p) ^ b σ) t ≤ TV (ψN p (t0 + n)) w t ∧
      (IsMLE w t → H p (fun σ => p ^ a σ * (1 - p) ^ b σ) t = TV (ψN p (t0 + n)) w t) := by
  have hp0 : 0 < p := by linarith
  have r0 : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have r1 : (1 - p) / p ≤ 1 := by rw [div_le_one hp0]; linarith
  intro n t
  induction t with
  | leaf g =>
    intro a b w t0 hab hS
    rw [H_leaf]
    simp only [TV, Nat.add_zero]
    have key : ∀ σ, p ^ a σ * (1 - p) ^ b σ = p ^ t0 * ((1 - p) / p) ^ b σ := by
      intro σ
      rw [← hab σ, div_pow, pow_add]; field_simp
    have hb : ∀ σ, (((t0 : ℤ) - Sv σ w) / 2).toNat = b σ := by
      intro σ; have := hS σ; have := hab σ; omega
    have hle : (((t0 : ℤ) - top w) / 2).toNat ≤ b g := by
      rw [← hb g]; apply Int.toNat_le_toNat; have := Sv_le_top g w; omega
    refine ⟨?_, ?_⟩
    · rw [key, ψN]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0 r1 hle) (pow_nonneg hp0.le _)
    · intro hm
      have htop : Sv g w = top w := le_antisymm (Sv_le_top g w) (by
        obtain ⟨σ, hσ⟩ := exists_Sv_top w; rw [← hσ]; exact hm σ)
      rw [key, ψN, ← hb g, htop]
  | @game n i j h x y ihx ihy =>
    intro a b w t0 hab hS
    rw [H_game, weight_step, weight_step]
    have hsum : t0 + (n + 1) = (t0 + 1) + n := by omega
    simp only [TV, hsum]
    have hji : ∀ σ : Ord3, Better σ j i ↔ ¬ Better σ i j := by
      intro σ
      have hne : σ i ≠ σ j := fun e => h (σ.injective e)
      simp only [Better]; constructor
      · intro h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
      · intro h1; rcases lt_or_gt_of_ne hne with h2 | h2
        · exact absurd h2 h1
        · exact h2
    obtain ⟨hx1, hx2⟩ := ihx (fun σ => a σ + if Better σ i j then 1 else 0)
      (fun σ => b σ + if Better σ i j then 0 else 1) (w + res i j) (t0 + 1)
      (by intro σ; have := hab σ; split_ifs <;> omega)
      (by intro σ; rw [Sv_add, Sv_res σ i j h, ← hS σ]; split_ifs <;> push_cast <;> ring)
    obtain ⟨hy1, hy2⟩ := ihy (fun σ => a σ + if Better σ j i then 1 else 0)
      (fun σ => b σ + if Better σ j i then 0 else 1) (w + res j i) (t0 + 1)
      (by intro σ; have := hab σ; split_ifs <;> omega)
      (by intro σ; rw [Sv_add, Sv_res σ j i (Ne.symm h), ← hS σ]; split_ifs <;> push_cast <;> ring)
    refine ⟨add_le_add hx1 hy1, ?_⟩
    rintro ⟨mx, my⟩
    rw [hx2 mx, hy2 my]

/-- Bellman upper bound: no tree beats the value function -/
theorem TV_le_VT {α : Type} (ψ : ℤ → F) :
    ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3), TV ψ w t ≤ VT ψ n w := by
  intro n t
  induction t with
  | leaf g => intro w; rfl
  | @game n i j h x y ihx ihy =>
    intro w
    simp only [TV]
    obtain ⟨k, hk | hk⟩ := res_game i j h
    · calc TV ψ (w + res i j) x + TV ψ (w + res j i) y
          ≤ VT ψ n (w + res i j) + VT ψ n (w + res j i) := add_le_add (ihx _) (ihy _)
        _ = QT ψ n w k := by rw [res_swap i j h, hk, v3_add_neg]; rfl
        _ ≤ VT ψ (n + 1) w := QT_le_VT ψ n w k
    · calc TV ψ (w + res i j) x + TV ψ (w + res j i) y
          ≤ VT ψ n (w + res i j) + VT ψ n (w + res j i) := add_le_add (ihx _) (ihy _)
        _ = QT ψ n w k := by
            rw [res_swap i j h, hk, v3_neg_neg, v3_add_neg, QT, add_comm]
        _ ≤ VT ψ (n + 1) w := QT_le_VT ψ n w k

lemma goodT_of_marginO (w : V3) (i j : Fin 3) (h : i ≠ j) (k : Fin 3)
    (hk : res i j = (tg k).v ∨ res i j = -(tg k).v)
    (hm : ∀ i' j' : Fin 3, i' ≠ j' → marginO w i j ≤ marginO w i' j') : GoodT w k := by
  intro k'
  have e : margin w (tg k).v = marginO w i j := by
    rw [marginO_eq w i j h]; rcases hk with hk | hk <;> rw [hk]; rw [margin_neg]
  obtain ⟨t0, t1, t2⟩ := tg_res
  rw [e]
  fin_cases k'
  · simp only [Fin.zero_eta]; rw [t0, ← marginO_eq w 0 2 (by decide)]; exact hm 0 2 (by decide)
  · simp only [Fin.mk_one]; rw [t1, ← marginO_eq w 0 1 (by decide)]; exact hm 0 1 (by decide)
  · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, t2, ← marginO_eq w 1 2 (by decide)]
    exact hm 1 2 (by decide)

/-- a minimum-margin tree attains the value function -/
theorem TV_eq_VT_of_IsMM {α : Type} (ψ : ℤ → F) (hψ : Monotone ψ) :
    ∀ {n : ℕ} (t : Strategy 3 α n) (w : V3), Par w → IsMM w t → TV ψ w t = VT ψ n w := by
  intro n t
  induction t with
  | leaf g => intro w _ _; rfl
  | @game n i j h x y ihx ihy =>
    intro w hw ⟨hm, hx, hy⟩
    simp only [TV]
    rw [ihx _ (par_add_res hw i j h) hx, ihy _ (par_add_res hw j i (Ne.symm h)) hy]
    obtain ⟨k, hk⟩ := res_game i j h
    have hg := goodT_of_marginO w i j h k hk hm
    rw [VT_eq_QT_good ψ hψ n w hw k hg, res_swap i j h]
    rcases hk with hk | hk
    · rw [hk, v3_add_neg]; rfl
    · rw [hk, v3_neg_neg, v3_add_neg, QT, add_comm]

end MM33K3
