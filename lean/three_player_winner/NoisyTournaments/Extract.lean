import NoisyTournaments.Fast
import NoisyTournaments.StratEval

/-!
# Explicit optimal strategies

`extractW` / `extractR` read an explicit strategy (a `Strategy` tree in actual player labels)
off verified DP tables; `hStratValA` evaluates any strategy exactly with fast leaf evaluators,
and `hStratValA_eq` + `success_eq_hStratVal` turn that into `success (2/3) t = value`.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

variable {K : ℕ} {α : Type}

/-- Fast integer value of a fixed strategy on array states. -/
def hStratValA (leafA : α → St → ℕ) : {n : ℕ} → Strategy K α n → St → ℕ
  | _, .leaf g, a => leafA g a
  | _, .game i j _ x y, a =>
      gainA K a i j * hStratValA leafA x (addNetA K a i j)
        + gainA K a j i * hStratValA leafA y (addNetA K a j i)

lemma hStratValA_eq (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (leafA : α → St → ℕ)
    (hleaf : ∀ g a, a.size = K * K →
      leafA g a = ∑ σ, if correct g σ then 2 ^ agree σ (toNet K a) else 0)
    {n : ℕ} (t : Strategy K α n) (a : St) (ha : a.size = K * K) :
    hStratValA leafA t a = hStratVal correct t (toNet K a) := by
  induction t generalizing a with
  | leaf g => exact hleaf g a ha
  | game i j hij x y ihx ihy =>
    simp only [hStratValA, hStratVal]
    rw [ihx _ (by rw [size_addNetA, ha]), ihy _ (by rw [size_addNetA, ha]),
      toNet_addNetA ha hij, toNet_addNetA ha (Ne.symm hij)]
    rfl

/-! ## Leaf evaluators for fixed guesses -/

/-- Winner leaf for guess `x`. -/
def leafWg (K : ℕ) (grp : Array (List (Array ℕ))) (x : Fin K) (a : St) : ℕ :=
  zsumFast (grp[x.val]!) (a.map Int.toNat)

lemma leafWg_spec (x : Fin K) (a : St) (ha : a.size = K * K) :
    leafWg K (groupsW K) x a
      = ∑ σ, if WinnerCorrect x σ then 2 ^ agree σ (toNet K a) else 0 :=
  zsumFast_eq ha x

/-- Ranking leaf for guess `τ`. -/
def leafRg (K : ℕ) (τ : Equiv.Perm (Fin K)) (a : St) : ℕ :=
  2 ^ ((aboveList τ).toArray.foldl (fun s idx => s + (a.map Int.toNat)[idx]!) 0)

lemma leafRg_spec (τ : Equiv.Perm (Fin K)) (a : St) (ha : a.size = K * K) :
    leafRg K τ a = ∑ σ, if RankCorrect τ σ then 2 ^ agree σ (toNet K a) else 0 := by
  rw [leafRg, aboveSum_eq ha, Finset.sum_eq_single τ]
  · rw [if_pos (show RankCorrect τ τ from rfl)]
  · intro b _ hb; exact if_neg (show ¬ RankCorrect τ b from Ne.symm hb)
  · simp

/-! ## Extraction -/

/-- Argmax of `f` over a nonempty list (first maximiser). -/
def argmaxL {β : Type} (f : β → ℕ) (d : β) (l : List β) : β :=
  (l.foldl (fun (b : β × ℕ) x => if f x > b.2 then (x, f x) else b) (d, f d)).1

/-- Child value: table lookup (or a direct leaf value when `r = 0`). -/
def childVal (K : ℕ) (T : Tables) (leafV : St → ℕ) (r : ℕ) (c : St) : ℕ :=
  if r = 0 then leafV c else ((T[r]?.getD {})[canonFn K c]?).getD 0

/-- Best game at a state with `r + 1` games left. -/
def bestPair (K : ℕ) (T : Tables) (leafV : St → ℕ) (r : ℕ) (a : St) (dflt : Fin K × Fin K) :
    Fin K × Fin K :=
  argmaxL (fun x : Fin K × Fin K => gainA K a x.1 x.2 * childVal K T leafV r (addNetA K a x.1 x.2)
      + gainA K a x.2 x.1 * childVal K T leafV r (addNetA K a x.2 x.1)) dflt (pairsLTList K)

/-- Read an explicit strategy off the tables. -/
def extract (K : ℕ) (hK : 2 ≤ K) (T : Tables) (leafV : St → ℕ) (bestGuess : St → α) :
    (r : ℕ) → St → Strategy K α r
  | 0, a => .leaf (bestGuess a)
  | r + 1, a =>
    let d0 : Fin K × Fin K := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let x := bestPair K T leafV r a d0
    if h : x.1 ≠ x.2 then
      .game x.1 x.2 h (extract K hK T leafV bestGuess r (addNetA K a x.1 x.2))
        (extract K hK T leafV bestGuess r (addNetA K a x.2 x.1))
    else
      .game d0.1 d0.2 (by simp [d0, Fin.ext_iff]) (extract K hK T leafV bestGuess r (addNetA K a d0.1 d0.2))
        (extract K hK T leafV bestGuess r (addNetA K a d0.2 d0.1))

/-- Winner: best guess (largest mass). -/
def bestGuessW (K : ℕ) (hK : 2 ≤ K) (grp : Array (List (Array ℕ))) (a : St) : Fin K :=
  argmaxL (fun x => leafWg K grp x a) ⟨0, by omega⟩ (List.finRange K)

/-- Ranking: best guess (most likely order). -/
def bestGuessR (K : ℕ) (perms : List (Equiv.Perm (Fin K))) (a : St) : Equiv.Perm (Fin K) :=
  argmaxL (fun τ => leafRg K τ a) 1 perms

/-- Explicit winner strategy of horizon `N` read off winner tables `T`. -/
def extractW (K : ℕ) (hK : 2 ≤ K) (T : Tables) (N : ℕ) : Strategy K (Fin K) N :=
  let grp := groupsW K
  extract K hK T (fun c => listMax (List.finRange K) (fun x => leafWg K grp x c))
    (bestGuessW K hK grp) N (zeroSt K)

/-- Explicit ranking strategy of horizon `N` read off ranking tables `T`. -/
def extractR (K : ℕ) (hK : 2 ≤ K) (T : Tables) (N : ℕ) : Strategy K (Equiv.Perm (Fin K)) N :=
  let perms := permList K
  extract K hK T (fun c => listMax perms (fun τ => leafRg K τ c)) (bestGuessR K perms) N (zeroSt K)

/-- Check the exact values of the extracted winner strategies. -/
def checkStratsW (K : ℕ) (hK : 2 ≤ K) (T : Tables) (vals : List (ℕ × ℕ)) : Bool :=
  let grp := groupsW K
  vals.all (fun nv => hStratValA (leafWg K grp) (extractW K hK T nv.1) (zeroSt K) == nv.2)

/-- Check the exact values of the extracted ranking strategies. -/
def checkStratsR (K : ℕ) (hK : 2 ≤ K) (T : Tables) (vals : List (ℕ × ℕ)) : Bool :=
  vals.all (fun nv => hStratValA (leafRg K) (extractR K hK T nv.1) (zeroSt K) == nv.2)

lemma zeroSt_size (K : ℕ) : (zeroSt K).size = K * K := by simp [zeroSt]

theorem successW_extract (hK : 2 ≤ K) (T : Tables) (vals : List (ℕ × ℕ))
    (h : checkStratsW K hK T vals = true) :
    ∀ nv ∈ vals, successW (2 / 3 : ℚ) (extractW K hK T nv.1)
      = (nv.2 : ℚ) / ((K.factorial : ℕ) * 3 ^ nv.1 : ℚ) := by
  intro nv hnv
  simp only [checkStratsW, List.all_eq_true, beq_iff_eq] at h
  have h1 := h nv hnv
  rw [hStratValA_eq WinnerCorrect _ (fun g a ha => leafWg_spec g a ha) _ _ (zeroSt_size K),
    toNet_zeroSt] at h1
  rw [successW, success_eq_hStratVal, h1]

theorem successR_extract (hK : 2 ≤ K) (T : Tables) (vals : List (ℕ × ℕ))
    (h : checkStratsR K hK T vals = true) :
    ∀ nv ∈ vals, successR (2 / 3 : ℚ) (extractR K hK T nv.1)
      = (nv.2 : ℚ) / ((K.factorial : ℕ) * 3 ^ nv.1 : ℚ) := by
  intro nv hnv
  simp only [checkStratsR, List.all_eq_true, beq_iff_eq] at h
  have h1 := h nv hnv
  rw [hStratValA_eq RankCorrect _ (fun g a ha => leafRg_spec g a ha) _ _ (zeroSt_size K),
    toNet_zeroSt] at h1
  rw [successR, success_eq_hStratVal, h1]

end NoisyTournament.Impl
