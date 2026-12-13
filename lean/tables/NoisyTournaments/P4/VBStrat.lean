import NoisyTournaments.Extract
import NoisyTournaments.VolumeBound
import P4Kernel

/-!
# Ranking optima equal to the volume bound, from explicit strategies (agent P4)

For a cell `(K, N)` where an explicit strategy attains the volume bound `vb_R`, the optimum is the
volume bound. Strategies are full depth-`N` trees stored as preorder byte strings (one byte per
game, `28 + i*K + j`: `i` plays `j`, first child = `i` won); the leaf guesses are chosen by an
untrusted exact subset DP (`bestRank`) and turned into permutations with a run-time check
(`permOfRank`). Soundness never depends on the data or on the guess routine: the strategy is
whatever tree `decodeR` returns, and its exact value is computed by the verified evaluator
(`hStratValAPar = hStratValA`, `hStratValA_eq`, `success_eq_hStratVal`).
-/

namespace NoisyTournament.Impl

open NoisyTournament

/-- Permutation from a rank array `f` and a claimed inverse `g`, checked at run time
(identity if the check fails). -/
def permOfRank (K : ℕ) (f g : Array ℕ) : Equiv.Perm (Fin K) :=
  if h : (∀ i : Fin K, f[i.val]! < K) ∧ (∀ i : Fin K, g[i.val]! < K) ∧
      (∀ i : Fin K, g[f[i.val]!]! = i.val) ∧ (∀ i : Fin K, f[g[i.val]!]! = i.val) then
    { toFun := fun i => ⟨f[i.val]!, h.1 i⟩
      invFun := fun i => ⟨g[i.val]!, h.2.1 i⟩
      left_inv := fun i => Fin.ext (h.2.2.1 i)
      right_inv := fun i => Fin.ext (h.2.2.2 i) }
  else 1

/-- Leaf guess: the most likely order found by the (untrusted) subset DP. -/
def guessR (K : ℕ) (a : St) : Equiv.Perm (Fin K) :=
  let f := bestRank K a
  permOfRank K f (invRank K f)

/-- Game from a code `i*K + j` (a fixed game `0` vs `1` if the code is invalid). -/
def pairOfCode (K : ℕ) (hK : 2 ≤ K) (c : ℕ) : {x : Fin K × Fin K // x.1 ≠ x.2} :=
  if h : c / K < K ∧ c % K < K ∧ c / K ≠ c % K then
    ⟨(⟨c / K, h.1⟩, ⟨c % K, h.2.1⟩), fun e => h.2.2 (congrArg Fin.val e)⟩
  else
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩

/-- The full depth-`r` ranking strategy encoded in preorder at position `pos` of `data`
(subtrees in parallel while `par ≤ r`). -/
def decodeR (K : ℕ) (hK : 2 ≤ K) (data : ByteArray) (par : ℕ) :
    (r : ℕ) → ℕ → St → Strategy K (Equiv.Perm (Fin K)) r
  | 0, _, a => .leaf (guessR K a)
  | r + 1, pos, a =>
    let x := pairOfCode K hK ((data[pos]!).toNat - 28)
    if par ≤ r then
      let t1 := Task.spawn fun _ => decodeR K hK data par r (pos + 1) (addNetA K a x.1.1 x.1.2)
      let t2 := Task.spawn fun _ => decodeR K hK data par r (pos + 2 ^ r) (addNetA K a x.1.2 x.1.1)
      .game x.1.1 x.1.2 x.2 t1.get t2.get
    else
      .game x.1.1 x.1.2 x.2 (decodeR K hK data par r (pos + 1) (addNetA K a x.1.1 x.1.2))
        (decodeR K hK data par r (pos + 2 ^ r) (addNetA K a x.1.2 x.1.1))

/-- Parallel version of `hStratValA` (subtrees in parallel while `par ≤` remaining depth). -/
def hStratValAPar {K : ℕ} {α : Type} (leafA : α → St → ℕ) (par : ℕ) :
    {n : ℕ} → Strategy K α n → St → ℕ
  | _, .leaf g, a => leafA g a
  | n + 1, .game i j _ x y, a =>
    if par ≤ n then
      let t1 := Task.spawn fun _ => hStratValAPar leafA par x (addNetA K a i j)
      let t2 := Task.spawn fun _ => hStratValAPar leafA par y (addNetA K a j i)
      gainA K a i j * t1.get + gainA K a j i * t2.get
    else
      gainA K a i j * hStratValAPar leafA par x (addNetA K a i j)
        + gainA K a j i * hStratValAPar leafA par y (addNetA K a j i)

lemma hStratValAPar_eq {K : ℕ} {α : Type} (leafA : α → St → ℕ) (par : ℕ) :
    ∀ {n : ℕ} (t : Strategy K α n) (a : St), hStratValAPar leafA par t a = hStratValA leafA t a := by
  intro n t
  induction t with
  | leaf g => intro a; rfl
  | @game n i j hij x y ihx ihy =>
    intro a
    simp only [hStratValAPar, hStratValA]
    split_ifs
    · show gainA K a i j * hStratValAPar leafA par x (addNetA K a i j)
          + gainA K a j i * hStratValAPar leafA par y (addNetA K a j i) = _
      rw [ihx, ihy]
    · rw [ihx, ihy]

/-- Fast ranking leaf for guess `τ` (native `agreeA` on the rank array). -/
def leafRgFast (K : ℕ) (τ : Equiv.Perm (Fin K)) (a : St) : ℕ := leafRankA K (rankArr τ) a

lemma leafRgFast_spec {K : ℕ} (τ : Equiv.Perm (Fin K)) (a : St) :
    leafRgFast K τ a = ∑ σ, if RankCorrect τ σ then 2 ^ agree σ (toNet K a) else 0 := by
  rw [leafRgFast, leafRankA, agreeA_rankArr, Finset.sum_eq_single τ]
  · rw [if_pos (show RankCorrect τ τ from rfl)]
  · intro b _ hb; exact if_neg (show ¬ RankCorrect τ b from Ne.symm hb)
  · simp

/-- Exact success of a decoded strategy from its native integer value. -/
theorem successR_decodeR {K : ℕ} (hK : 2 ≤ K) (data : ByteArray) (par N v : ℕ)
    (h : hStratValAPar (leafRgFast K) par (decodeR K hK data par N 0 (zeroSt K)) (zeroSt K) = v) :
    successR (2 / 3 : ℚ) (decodeR K hK data par N 0 (zeroSt K))
      = (v : ℚ) / ((K.factorial : ℕ) * 3 ^ N : ℚ) := by
  rw [hStratValAPar_eq, hStratValA_eq RankCorrect _ (fun g a _ => leafRgFast_spec g a) _ _
    (zeroSt_size K), toNet_zeroSt] at h
  rw [successR, success_eq_hStratVal, h]

/-- An attained volume bound is the optimum. -/
theorem isOptimalR_of_vb {K N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) (v : ℚ)
    (ht : successR (2 / 3 : ℚ) t = v)
    (hvb : ((K.factorial : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) K.factorial N (2 ^ N) = v) :
    IsOptimalR (2 / 3 : ℚ) K N v :=
  ⟨fun s => hvb ▸ vb_R (by norm_num) (by norm_num) s, t, ht⟩

/-- Integer form of `topSum` at `p = 2/3` (units `1/3^N`). -/
def topSumNat (c N m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (N + 1),
    min (c * N.choose j) (m - min m (c * ∑ i ∈ Finset.range j, N.choose i)) * 2 ^ (N - j)

lemma topSum_two_thirds (c N m : ℕ) :
    topSum (2 / 3 : ℚ) c N m = (topSumNat c N m : ℚ) / 3 ^ N := by
  unfold topSum topSumNat
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h3 : (3 : ℚ) ^ N = 3 ^ (N - j) * 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [h3, div_pow, show (1 : ℚ) - 2 / 3 = 1 / 3 by norm_num, div_pow, one_pow]
  field_simp

/-- The ranking volume bound at `p = 2/3` as an integer over `K! · 3^N`. -/
theorem vbR_value {K N n : ℕ} (h : topSumNat K.factorial N (2 ^ N) = n) :
    ((K.factorial : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) K.factorial N (2 ^ N)
      = (n : ℚ) / ((K.factorial : ℕ) * 3 ^ N : ℚ) := by
  rw [topSum_two_thirds, h]
  have : ((K.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
  field_simp

end NoisyTournament.Impl
