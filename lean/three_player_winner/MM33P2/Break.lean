import MM33P2.Build
import NoisyTournaments.Tables.W3
import NoisyTournaments.Tables.Ext.W3_13_30
import NoisyTournaments.Tables.Ext.W3_31_40

/-!
# P2(e): `p = 2/3` is a breakpoint of `P_W(3,N)` for `N = 9..36`

`Vfun N p = (1/3!)·dp N 0` is the optimal winner probability (`isOptimalW_Vfun`, LA's Bellman theorem).
For each `N ∈ [9, 36]` two policy strategies (tables `buildT N 1`, `buildT N 2`, verified by the kernel-
proved checker `checkT_sound` and evaluated by `native_decide`) are both optimal at `p = 2/3` (their value
equals LA's verified table value `hDP N 0/(6·3^N)`), and their success polynomials have different
derivatives at `2/3`. Hence `Vfun N` is not differentiable at `2/3` (`not_differentiable_of_two`: the
optimum dominates both and touches both at `2/3`), so it is not a polynomial on any neighbourhood of
`2/3`: `p = 2/3` is a breakpoint of the piecewise polynomial `P_W(3,N)`.
-/

namespace MM33P2

open Finset NoisyTournament MM33K3 Filter Topology

/-! ## Analysis -/

/-- the success polynomial with coefficients `a` -/
def sWpoly {F : Type*} [Field F] (a : ℕ → ℕ) (N : ℕ) (p : F) : F :=
  (1 / 6) * ∑ j ∈ range (N + 1), (a j : F) * (p ^ (N - j) * (1 - p) ^ j)

/-- its derivative -/
def sWder {F : Type*} [Field F] (a : ℕ → ℕ) (N : ℕ) (p : F) : F :=
  (1 / 6) * ∑ j ∈ range (N + 1), (a j : F) *
    (((N - j : ℕ) : F) * p ^ (N - j - 1) * (1 - p) ^ j + p ^ (N - j) * ((j : F) * (1 - p) ^ (j - 1) * (-1)))

theorem hasDerivAt_sWpoly (a : ℕ → ℕ) (N : ℕ) (p : ℝ) :
    HasDerivAt (fun p : ℝ => sWpoly a N p) (sWder a N p) p := by
  unfold sWpoly sWder
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.const_mul
  have h1 := (hasDerivAt_id p).pow (N - j)
  have h2 := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).pow j
  convert h1.mul h2 using 1
  all_goals first
    | (funext y; simp [Pi.pow_apply])
    | (simp only [Pi.pow_apply, id, Pi.sub_apply]; ring)

lemma sWpoly_cast (a : ℕ → ℕ) (N : ℕ) (q : ℚ) : ((sWpoly a N q : ℚ) : ℝ) = sWpoly a N (q : ℝ) := by
  simp [sWpoly]

lemma sWder_cast (a : ℕ → ℕ) (N : ℕ) (q : ℚ) : ((sWder a N q : ℚ) : ℝ) = sWder a N (q : ℝ) := by
  simp [sWder]

/-- **Breakpoint criterion.** If `V` dominates `f₁, f₂`, touches both at `p₀`, and `f₁, f₂` have
different derivatives at `p₀`, then `V` is not differentiable at `p₀`. -/
theorem not_differentiable_of_two {V f₁ f₂ : ℝ → ℝ} {p₀ d₁ d₂ : ℝ} (h₁ : ∀ p, f₁ p ≤ V p)
    (h₂ : ∀ p, f₂ p ≤ V p) (e₁ : f₁ p₀ = V p₀) (e₂ : f₂ p₀ = V p₀) (hd₁ : HasDerivAt f₁ d₁ p₀)
    (hd₂ : HasDerivAt f₂ d₂ p₀) (hne : d₁ ≠ d₂) : ¬ DifferentiableAt ℝ V p₀ := by
  intro hV
  have hV' := hV.hasDerivAt
  have m₁ : IsLocalMin (fun p => V p - f₁ p) p₀ :=
    Filter.Eventually.of_forall (fun p => by simp only; rw [e₁, sub_self]; linarith [h₁ p])
  have m₂ : IsLocalMin (fun p => V p - f₂ p) p₀ :=
    Filter.Eventually.of_forall (fun p => by simp only; rw [e₂, sub_self]; linarith [h₂ p])
  have z₁ := m₁.hasDerivAt_eq_zero (hV'.sub hd₁)
  have z₂ := m₂.hasDerivAt_eq_zero (hV'.sub hd₂)
  exact hne (by linarith)

/-- the optimal winner probability for three players, as a function of `p` -/
noncomputable def Vfun (N : ℕ) (p : ℝ) : ℝ :=
  (((Nat.factorial 3 : ℕ) : ℝ))⁻¹ * dp (α := Fin 3) WinnerCorrect p N (fun _ _ => 0)

theorem isOptimalW_Vfun (N : ℕ) (p : ℝ) : IsOptimalW p 3 N (Vfun N p) :=
  isOptimalW_dp (K := 3) (by norm_num) p N

theorem isOptimalW_unique {p v v' : ℝ} {N : ℕ} (h : IsOptimalW p 3 N v) (h' : IsOptimalW p 3 N v') :
    v = v' := by
  obtain ⟨h1, t, ht⟩ := h
  obtain ⟨h1', t', ht'⟩ := h'
  exact le_antisymm (ht ▸ h1' t) (ht' ▸ h1 t')

/-- a breakpoint: the optimum is not a polynomial on any neighbourhood of `p₀` -/
theorem not_poly_of_not_diff {N : ℕ} {p₀ : ℝ} (h : ¬ DifferentiableAt ℝ (Vfun N) p₀) :
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - p₀| < ε → IsOptimalW p 3 N (R.eval p) := by
  rintro ⟨R, ε, hε, hR⟩
  apply h
  have hev : (fun p => R.eval p) =ᶠ[𝓝 p₀] Vfun N := by
    filter_upwards [Metric.ball_mem_nhds p₀ hε] with p hp
    exact isOptimalW_unique (hR p (by simpa [Real.dist_eq] using hp)) (isOptimalW_Vfun N p)
  exact (Polynomial.differentiableAt R).congr_of_eventuallyEq hev.symm

/-! ## The certificate check -/

def zeroNS : NS := (0, 0, 0)

def rootVec (T : Table) (N : ℕ) : List ℕ :=
  match T[(N, zeroNS)]? with
  | some e => e.2
  | none => []

def coefOf (v : List ℕ) (N : ℕ) : ℕ → ℕ := fun j => v.getD (N - j) 0

def fullCheck (N hval : ℕ) (T₁ T₂ : Table) : Bool :=
  checkT T₁ (N + 1) && checkT T₂ (N + 1) && (T₁[(N, zeroNS)]?).isSome && (T₂[(N, zeroNS)]?).isSome &&
  (sWpoly (coefOf (rootVec T₁ N) N) N (2 / 3 : ℚ) == (hval : ℚ) / (6 * 3 ^ N)) &&
  (sWpoly (coefOf (rootVec T₂ N) N) N (2 / 3 : ℚ) == (hval : ℚ) / (6 * 3 ^ N)) &&
  (sWder (coefOf (rootVec T₁ N) N) N (2 / 3 : ℚ) != sWder (coefOf (rootVec T₂ N) N) N (2 / 3 : ℚ))

end MM33P2

namespace MM33P2

open Finset NoisyTournament MM33K3 Filter Topology

lemma coefOf_eq (T : Table) (N : ℕ) (e : Fin 3 × List ℕ) (he : T[(N, zeroNS)]? = some e)
    (h : checkT T (N + 1) = true) (j : ℕ) (hj : j ≤ N) :
    coefOf (rootVec T N) N j = acoef (polStrat (polT T) (guessT T) N (0, 0, 0)) j := by
  rw [acoef_polStrat _ _ N j hj, coefOf, rootVec, he]
  simp only
  rw [checkT_sound T (N + 1) h N zeroNS e he, getD_vecOf _ _ _ (by omega)]
  rfl

lemma successW_eq_sWpoly (T : Table) (N : ℕ) (e : Fin 3 × List ℕ) (he : T[(N, zeroNS)]? = some e)
    (h : checkT T (N + 1) = true) (p : ℝ) :
    successW p (polStrat (polT T) (guessT T) N (0, 0, 0)) = sWpoly (coefOf (rootVec T N) N) N p := by
  rw [successW_eq_acoef, sWpoly]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefOf_eq T N e he h j (by simpa [Nat.lt_succ_iff] using hj)]

/-- **Soundness of the breakpoint certificate.** If `hDP N 0 = hval` (LA's verified tables) and
`fullCheck N hval T₁ T₂` holds, then `P_W(3,N)` (`Vfun N`) is not differentiable at `p = 2/3`, and
`2/3` is a breakpoint: no polynomial equals the optimum on any neighbourhood of `2/3`. -/
theorem breakpoint_of_check (N hval : ℕ)
    (hD : hDP (α := Fin 3) WinnerCorrect N (fun _ _ => 0) = hval) (T₁ T₂ : Table)
    (hc : fullCheck N hval T₁ T₂ = true) :
    ¬ DifferentiableAt ℝ (Vfun N) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 N (R.eval p) := by
  simp only [fullCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨c₁, c₂⟩, s₁⟩, s₂⟩, v₁⟩, v₂⟩, dne⟩ := hc
  obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.1 s₁
  obtain ⟨e₂, he₂⟩ := Option.isSome_iff_exists.1 s₂
  -- the optimum at 2/3
  have hopt : IsOptimalW (2 / 3 : ℝ) 3 N ((hval : ℝ) / (6 * 3 ^ N)) := by
    have h := isOptimal_hDP (F := ℝ) (K := 3) (α := Fin 3) WinnerCorrect (by norm_num) N
    rw [hD] at h
    unfold IsOptimalW
    convert h using 2
    norm_num [Nat.factorial]
  have hV : Vfun N (2 / 3) = (hval : ℝ) / (6 * 3 ^ N) :=
    isOptimalW_unique (isOptimalW_Vfun N _) hopt
  have c23 : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have val : ∀ (T : Table) (e : Fin 3 × List ℕ), T[(N, zeroNS)]? = some e → checkT T (N + 1) = true →
      sWpoly (coefOf (rootVec T N) N) N (2 / 3 : ℚ) = (hval : ℚ) / (6 * 3 ^ N) →
      successW (2 / 3 : ℝ) (polStrat (polT T) (guessT T) N (0, 0, 0)) = Vfun N (2 / 3) := by
    intro T e he hcT hv
    rw [successW_eq_sWpoly T N e he hcT, hV, ← c23, ← sWpoly_cast, hv]
    push_cast; ring
  have der : ∀ (T : Table) (e : Fin 3 × List ℕ), T[(N, zeroNS)]? = some e → checkT T (N + 1) = true →
      HasDerivAt (fun p : ℝ => successW p (polStrat (polT T) (guessT T) N (0, 0, 0)))
        ((sWder (coefOf (rootVec T N) N) N (2 / 3 : ℚ) : ℚ) : ℝ) (2 / 3) := by
    intro T e he hcT
    rw [sWder_cast, c23]
    have : (fun p : ℝ => successW p (polStrat (polT T) (guessT T) N (0, 0, 0))) =
        fun p => sWpoly (coefOf (rootVec T N) N) N p := funext (successW_eq_sWpoly T N e he hcT)
    rw [this]
    exact hasDerivAt_sWpoly _ N _
  have nd : ¬ DifferentiableAt ℝ (Vfun N) (2 / 3) :=
    not_differentiable_of_two (fun p => (isOptimalW_Vfun N p).1 _) (fun p => (isOptimalW_Vfun N p).1 _)
      (val T₁ e₁ he₁ c₁ v₁) (val T₂ e₂ he₂ c₂ v₂) (der T₁ e₁ he₁ c₁) (der T₂ e₂ he₂ c₂)
      (fun h => dne (Rat.cast_injective h))
  exact ⟨nd, not_poly_of_not_diff nd⟩

end MM33P2
