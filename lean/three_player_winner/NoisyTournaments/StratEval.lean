import NoisyTournaments.NetDP

/-!
# Exact value of a fixed strategy in net-result form

`success_eq_hStratVal`: for every strategy `t` (p = 2/3),
`success t = hStratVal t 0 / (K! · 3^N)`, where `hStratVal` is the integer recursion over the
tree (leaf `Σ_{σ correct} 2^{agree σ d}`, gains `1`/`2`). Used to evaluate explicit strategies.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α : Type}

section General

variable {F : Type*} [Field F]
variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

/-- Net-result value of a fixed strategy (general `p`). -/
def netStratVal (p : F) : {n : ℕ} → Strategy K α n → Net K → F
  | _, .leaf g, d => ∑ σ, if correct g σ then netLik p σ d else 0
  | _, .game i j _ a b, d =>
      (if d i j < 0 then p * (1 - p) else 1) * netStratVal p a (addNet d i j)
        + (if d j i < 0 then p * (1 - p) else 1) * netStratVal p b (addNet d j i)

theorem stratVal_eq_netStratVal (p : F) {n : ℕ} (t : Strategy K α n) (w : Wins K)
    (hw : ∀ a, w a a = 0) :
    stratVal correct p t w = (p * (1 - p)) ^ minCount w * netStratVal correct p t (netOf w) := by
  induction t generalizing w with
  | leaf g =>
    simp only [stratVal, netStratVal, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs
    · exact lik_eq_netLik p σ w hw
    · simp
  | game i j hij a b iha ihb =>
    simp only [stratVal, netStratVal]
    rw [iha _ (addWin_diag hw hij), ihb _ (addWin_diag hw (Ne.symm hij)),
      minCount_addWin w hij, minCount_addWin w (Ne.symm hij), netOf_addWin w hij,
      netOf_addWin w (Ne.symm hij)]
    simp only [pow_add, mul_add]
    split_ifs <;> ring

end General

section Int23

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

/-- Integer value of a fixed strategy at `p = 2/3`. -/
def hStratVal : {n : ℕ} → Strategy K α n → Net K → ℕ
  | _, .leaf g, d => ∑ σ, if correct g σ then 2 ^ agree σ d else 0
  | _, .game i j _ a b, d =>
      hGain d i j * hStratVal a (addNet d i j) + hGain d j i * hStratVal b (addNet d j i)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem netStratVal_two_thirds {n : ℕ} (t : Strategy K α n) (d : Net K) (hd : Antisymm d) :
    netStratVal correct (2 / 3 : F) t d * 3 ^ (posPart d + n) = (hStratVal correct t d : F) := by
  induction t generalizing d with
  | leaf g =>
    simp only [netStratVal, hStratVal, add_zero, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs
    · rw [netLik_two_thirds]; field_simp
    · simp
  | @game n i j hij a b iha ihb =>
    simp only [netStratVal, hStratVal]
    have h1 := iha _ (antisymm_addNet hd hij)
    have h2 := ihb _ (antisymm_addNet hd (Ne.symm hij))
    have p1 := posPart_addNet hd hij
    have p2 := posPart_addNet hd (Ne.symm hij)
    have hji := hd i j
    push_cast
    rw [← h1, ← h2]
    simp only [hGain]
    by_cases hneg : d i j < 0
    · have hpos : ¬ d j i < 0 := by omega
      simp only [hneg, hpos, if_true, if_false] at p1 p2 ⊢
      have e1 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d i j) + n) * 9 := by
        rw [show posPart d + (n + 1) = posPart (addNet d i j) + n + 2 by omega]; ring
      have e2 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d j i) + n) := by
        rw [show posPart d + (n + 1) = posPart (addNet d j i) + n by omega]
      simp only [Nat.cast_ofNat, Nat.cast_one]
      linear_combination (2 / 3 * (1 - 2 / 3) * netStratVal correct (2 / 3 : F) a (addNet d i j)) * e1
        + netStratVal correct (2 / 3 : F) b (addNet d j i) * e2
    · by_cases hz : d j i < 0
      · simp only [hneg, hz, if_true, if_false] at p1 p2 ⊢
        have e1 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d i j) + n) := by
          rw [show posPart d + (n + 1) = posPart (addNet d i j) + n by omega]
        have e2 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d j i) + n) * 9 := by
          rw [show posPart d + (n + 1) = posPart (addNet d j i) + n + 2 by omega]; ring
        simp only [Nat.cast_ofNat, Nat.cast_one]
        linear_combination (netStratVal correct (2 / 3 : F) a (addNet d i j)) * e1
          + (2 / 3 * (1 - 2 / 3) * netStratVal correct (2 / 3 : F) b (addNet d j i)) * e2
      · simp only [hneg, hz, if_false] at p1 p2 ⊢
        have e1 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d i j) + n) := by
          rw [show posPart d + (n + 1) = posPart (addNet d i j) + n by omega]
        have e2 : (3 : F) ^ (posPart d + (n + 1)) = 3 ^ (posPart (addNet d j i) + n) := by
          rw [show posPart d + (n + 1) = posPart (addNet d j i) + n by omega]
        simp only [Nat.cast_one]
        linear_combination (netStratVal correct (2 / 3 : F) a (addNet d i j)) * e1
          + (netStratVal correct (2 / 3 : F) b (addNet d j i)) * e2

/-- **Exact value of any fixed strategy** at `p = 2/3`:
`success t = hStratVal t 0 / (K! · 3^N)`. -/
theorem success_eq_hStratVal {N : ℕ} (t : Strategy K α N) :
    success correct (2 / 3 : F) t
      = (hStratVal correct t (fun _ _ => 0) : F) / ((K.factorial : ℕ) * 3 ^ N : F) := by
  rw [success_eq_stratVal, stratVal_eq_netStratVal correct _ t _ (fun _ => rfl), minCount_zero,
    netOf_zero, pow_zero, one_mul]
  have h2 := netStratVal_two_thirds correct (F := F) t (fun _ _ => 0) (fun a b => by simp)
  have hp : posPart (fun _ _ => (0 : ℤ) : Net K) = 0 := by simp [posPart]
  rw [hp, zero_add] at h2
  rw [← h2]
  field_simp

end Int23

end NoisyTournament
