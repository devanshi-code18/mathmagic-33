import MM33LD.Thm6

/-!
# K = 3: the D-process and the exact value for every `N`

`cn w` sorts the absolute values of the coordinates (`top ≥ mid ≥ low ≥ 0`); the value
function is invariant under `cn`. The D-process: from a sorted state `(x, y, z)` play the split
`sD = (+,-,-)` (it separates the top two coordinates, the third moving with the second); it is a
minimum-margin split at every sorted state, so by Theorem 6' it is optimal, and the optimum is
the sum of the leaf payoffs of the D-process tree (`VR_Dsum`). Consequences: the K = 3 optimum is
one polynomial in `p` with integer coefficients `cK N j` independent of `p` (`optR3_poly`), and a
compressed layer recursion computes it (`numer`, `optR3_two_thirds`).
-/

namespace MM33K3

open Finset NoisyTournament

def low (w : V3) : ℤ := min3 (iabs w.a) (iabs w.b) (iabs w.c)

/-- sorted absolute values -/
def cn (w : V3) : V3 := ⟨top w, mid w, low w⟩

/-- sorted nonnegative state of equal parity -/
def SrtV (s : V3) : Prop := Srt s.a s.b s.c

lemma low_act (g : Gen) (w : V3) : low (act g w) = low w := by
  cases g <;> simp only [low, act, iabs_neg]
  · exact min3_12 _ _ _
  · exact min3_23 _ _ _
  · exact min3_13 _ _ _

lemma cn_act (g : Gen) (w : V3) : cn (act g w) = cn w := by
  simp only [cn, top_act, mid_act, low_act]

lemma srtV_cn (w : V3) (hw : Par w) : SrtV (cn w) := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cn, top, mid, low, max3, min3, iabs] <;> omega

lemma cn_sorted (x y z : ℤ) (h1 : x ≥ y) (h2 : y ≥ z) (h3 : z ≥ 0) : cn ⟨x, y, z⟩ = ⟨x, y, z⟩ := by
  ext <;> simp only [cn, top, mid, low, max3, min3, iabs] <;> omega

lemma top_cn (w : V3) : top (cn w) = top w := by
  simp only [cn, top, mid, low, max3, min3, iabs]; omega

lemma top_mod (w : V3) (hw : Par w) : top w % 2 = w.a % 2 := by
  obtain ⟨h1, h2⟩ := hw
  simp only [top, max3, iabs]; omega

lemma top_srtV {s : V3} (h : SrtV s) : top s = s.a := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [top, max3, iabs]; omega

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem VR_cn (ψ : ℤ → F) (r : ℕ) (w : V3) : VR ψ r (cn w) = VR ψ r w := by
  refine reduce_sorted (fun w => VR ψ r (cn w) = VR ψ r w) ?_ ?_ w
  · intro g w h; rwa [cn_act, VR_act] at h
  · intro x y z h1 h2 h3; rw [cn_sorted x y z h1 h2 h3]

lemma goodD {s : V3} (hs : SrtV s) : GoodR s sD :=
  (goodR_iff _ hs.2.2.2 sD).2 (margin_D_sorted s.a s.b s.c hs)

/-- leaves of the D-process tree with `r` steps from `s` -/
def DLeaves : ℕ → V3 → List V3
  | 0, s => [s]
  | r + 1, s => DLeaves r (cn (s + sD.v)) ++ DLeaves r (cn (s - sD.v))

/-- **Exact-value recursion (Theorem 6' consequence).** For every nondecreasing payoff `ψ` of
`S*`, the relaxed (= real) value at a sorted state is the sum of the payoffs of the leaves of the
D-process: `F_{r+1}(s) = F_r(cn(s + D)) + F_r(cn(s - D))`, `F_0(s) = ψ(top s)`. -/
theorem VR_Dsum (ψ : ℤ → F) (hψ : Monotone ψ) :
    ∀ (r : ℕ) (s : V3), SrtV s → VR ψ r s = ((DLeaves r s).map (fun l => ψ (top l))).sum := by
  intro r
  induction r with
  | zero => intro s _; simp [DLeaves, VR_zero]
  | succ r ih =>
    intro s hs
    have hp : Par s := hs.2.2.2
    rw [VR_eq_QR_good ψ hψ r s hp sD (goodD hs), QR, ← VR_cn ψ r (s + sD.v),
      ← VR_cn ψ r (s - sD.v), ih _ (srtV_cn _ (par_add_sg hp sD)),
      ih _ (srtV_cn _ (par_sub_sg hp sD))]
    simp [DLeaves, List.map_append, List.sum_append]

/-- the D-process can also be expanded at the leaves -/
theorem DLeaves_succ' : ∀ (r : ℕ) (s : V3),
    DLeaves (r + 1) s = (DLeaves r s).flatMap (fun l => [cn (l + sD.v), cn (l - sD.v)]) := by
  intro r
  induction r with
  | zero => intro s; simp [DLeaves]
  | succ r ih =>
    intro s
    rw [DLeaves, ih (cn (s + sD.v)), ih (cn (s - sD.v)), ← List.flatMap_append]
    rfl

/-- leaves are sorted, with `top ≤ top s + r` and the parity of `top s + r` -/
theorem DLeaves_inv : ∀ (r : ℕ) (s : V3), SrtV s → ∀ l ∈ DLeaves r s,
    SrtV l ∧ l.a ≤ s.a + r ∧ (l.a - s.a - r) % 2 = 0 := by
  intro r
  induction r with
  | zero => intro s hs l hl; simp [DLeaves] at hl; subst hl; exact ⟨hs, by omega, by omega⟩
  | succ r ih =>
    intro s hs l hl
    have hp : Par s := hs.2.2.2
    simp only [DLeaves, List.mem_append] at hl
    obtain ⟨h1, h2, -⟩ := top_children s hp sD
    have hpa : ∀ c : V3, (c = s + sD.v ∨ c = s - sD.v) → (top c - s.a - 1) % 2 = 0 := by
      intro c hc
      have hpc : Par c := by rcases hc with rfl | rfl; exact par_add_sg hp sD; exact par_sub_sg hp sD
      have hm := top_mod c hpc
      have hca : c.a = s.a + 1 ∨ c.a = s.a - 1 := by
        rcases hc with rfl | rfl
        · left; simp [Sg.v, sD, sgn]
        · right; simp [Sg.v, sD, sgn]
      omega
    have hts : top s = s.a := top_srtV hs
    rcases hl with hl | hl
    · have hc := srtV_cn _ (par_add_sg hp sD)
      obtain ⟨a1, a2, a3⟩ := ih _ hc l hl
      have e : (cn (s + sD.v)).a = top (s + sD.v) := rfl
      have := hpa _ (Or.inl rfl)
      refine ⟨a1, ?_, ?_⟩ <;> push_cast <;> omega
    · have hc := srtV_cn _ (par_sub_sg hp sD)
      obtain ⟨a1, a2, a3⟩ := ih _ hc l hl
      have e : (cn (s - sD.v)).a = top (s - sD.v) := rfl
      have := hpa _ (Or.inr rfl)
      refine ⟨a1, ?_, ?_⟩ <;> push_cast <;> omega

lemma srtV_zero : SrtV 0 := ⟨le_refl _, le_refl _, le_refl _, par_zero⟩

/-- the optimum as a sum over the leaves of the D-process -/
theorem optR3_eq_Dsum (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    optR3 p N = (6 : F)⁻¹ * ((DLeaves N 0).map (fun l => ψN p N l.a)).sum := by
  rw [optR3, VT_eq_VR _ (ψN_mono p hp hp1.le N) N 0 par_zero,
    VR_Dsum _ (ψN_mono p hp hp1.le N) N 0 srtV_zero]
  congr 2
  apply List.map_congr_left
  intro l hl
  rw [top_srtV (DLeaves_inv N 0 srtV_zero l hl).1]

/-- `c_N(j)`: number of D-process leaves whose leading order has exactly `j` upsets -/
def cK (N j : ℕ) : ℕ := (DLeaves N 0).countP (fun l => l.a = (N : ℤ) - 2 * j)

lemma list_sum_finset_sum {β : Type*} (L : List β) (S : Finset ℕ) (f : β → ℕ → F) :
    (L.map (fun l => ∑ j ∈ S, f l j)).sum = ∑ j ∈ S, (L.map (fun l => f l j)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

lemma list_sum_ite {β : Type*} (L : List β) (P : β → Bool) (c : F) :
    (L.map (fun l => if P l then c else 0)).sum = (L.countP P : F) * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    split_ifs with h <;> simp [h] <;> ring

/-- **The K = 3 optimum is one polynomial in `p`.** For every `N` and every `p ∈ (1/2, 1)`:
`P*_R(3, N) = (1/6) Σ_{j ≤ N} c_N(j) p^(N-j) (1-p)^j`, with integers `c_N(j) = cK N j`
(defined by the D-process, independent of `p`). -/
theorem optR3_poly (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    optR3 p N = (6 : F)⁻¹ * ∑ j ∈ range (N + 1), (cK N j : F) * p ^ (N - j) * (1 - p) ^ j := by
  rw [optR3_eq_Dsum p hp hp1 N]
  congr 1
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have key : ∀ l ∈ DLeaves N 0, ψN p N l.a =
      ∑ j ∈ range (N + 1), (if decide (l.a = (N : ℤ) - 2 * j) then p ^ (N - j) * (1 - p) ^ j else 0) := by
    intro l hl
    obtain ⟨⟨h1, h2, h3, -⟩, h4, h5⟩ := DLeaves_inv N 0 srtV_zero l hl
    simp only [V3.zero_a] at h4 h5
    set j := ((N - l.a) / 2).toNat with hj
    have hjN : j < N + 1 := by omega
    have hja : l.a = (N : ℤ) - 2 * j := by omega
    rw [Finset.sum_eq_single_of_mem j (mem_range.2 hjN)]
    · simp only [hja, decide_true, ite_true, ψN, sub_sub_cancel_left, neg_mul]
      have : (((N : ℤ) - (↑N - 2 * ↑j)) / 2).toNat = j := by omega
      rw [this, div_pow, ← pow_sub_mul_pow p (show j ≤ N by omega)]
      field_simp
    · intro j' _ hj'
      have : ¬ (l.a = (N : ℤ) - 2 * j') := by omega
      simp [this]
  rw [List.map_congr_left key, list_sum_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [list_sum_ite]; unfold cK; ring_nf

/-! ### compressed layer recursion (fast exact evaluation) -/

/-- add `c` copies of state `s` to a weighted list -/
def addW (s : V3) (c : ℕ) : List (V3 × ℕ) → List (V3 × ℕ)
  | [] => [(s, c)]
  | (s', c') :: L => if s' = s then (s', c' + c) :: L else (s', c') :: addW s c L

/-- one step of the D-process on a weighted list of states -/
def stepW (L : List (V3 × ℕ)) : List (V3 × ℕ) :=
  L.foldl (fun acc sc => addW (cn (sc.1 - sD.v)) sc.2 (addW (cn (sc.1 + sD.v)) sc.2 acc)) []

/-- the D-process states at depth `t` with multiplicities -/
def layer : ℕ → List (V3 × ℕ)
  | 0 => [(0, 1)]
  | t + 1 => stepW (layer t)

/-- weighted sum -/
def wsum {R : Type*} [CommSemiring R] (L : List (V3 × ℕ)) (f : V3 → R) : R :=
  (L.map (fun sc => (sc.2 : R) * f sc.1)).sum

lemma wsum_addW {R : Type*} [CommSemiring R] (s : V3) (c : ℕ) (L : List (V3 × ℕ)) (f : V3 → R) :
    wsum (addW s c L) f = wsum L f + c * f s := by
  induction L with
  | nil => simp [addW, wsum]
  | cons sc L ih =>
    obtain ⟨s', c'⟩ := sc
    unfold addW
    split_ifs with h
    · subst h; simp [wsum]; ring
    · simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

lemma wsum_foldl {R : Type*} [CommSemiring R] (L acc : List (V3 × ℕ)) (f : V3 → R) :
    wsum (L.foldl (fun acc sc => addW (cn (sc.1 - sD.v)) sc.2 (addW (cn (sc.1 + sD.v)) sc.2 acc))
      acc) f = wsum acc f + wsum L (fun s => f (cn (s + sD.v)) + f (cn (s - sD.v))) := by
  induction L generalizing acc with
  | nil => simp [wsum]
  | cons sc L ih =>
    simp only [List.foldl_cons]
    rw [ih, wsum_addW, wsum_addW]
    simp only [wsum, List.map_cons, List.sum_cons]; ring

lemma sum_flatMap_pair {R : Type*} [CommSemiring R] (L : List V3) (g h : V3 → V3) (f : V3 → R) :
    ((L.flatMap (fun l => [g l, h l])).map f).sum = (L.map (fun l => f (g l) + f (h l))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem wsum_layer {R : Type*} [CommSemiring R] :
    ∀ (t : ℕ) (f : V3 → R), wsum (layer t) f = ((DLeaves t 0).map f).sum := by
  intro t
  induction t with
  | zero => intro f; simp [layer, wsum, DLeaves]
  | succ t ih =>
    intro f
    rw [layer, stepW, wsum_foldl, ih, DLeaves_succ', sum_flatMap_pair]
    simp [wsum]

/-- numerator of the optimum at `p = 2/3`: `optR3 (2/3) N = numer N / (6 · 3^N)` -/
def numer (N : ℕ) : ℕ := wsum (layer N) (fun s => 2 ^ (((N : ℤ) + s.a) / 2).toNat)

theorem optR3_two_thirds (N : ℕ) :
    optR3 (2 / 3 : F) N = (numer N : F) / (6 * 3 ^ N) := by
  rw [optR3_eq_Dsum (2 / 3 : F) (by norm_num) (by norm_num) N, numer]
  have h := wsum_layer (R := ℕ) N (fun s => 2 ^ (((N : ℤ) + s.a) / 2).toNat)
  rw [h]
  have key : ∀ l ∈ DLeaves N 0, ψN (2 / 3 : F) N l.a =
      ((2 ^ (((N : ℤ) + l.a) / 2).toNat : ℕ) : F) / 3 ^ N := by
    intro l hl
    obtain ⟨⟨h1, h2, h3, -⟩, h4, h5⟩ := DLeaves_inv N 0 srtV_zero l hl
    simp only [V3.zero_a] at h4 h5
    set j := ((N - l.a) / 2).toNat with hj
    have e1 : (((N : ℤ) + l.a) / 2).toNat = N - j := by omega
    simp only [ψN, e1, ← hj]
    have hjN : j ≤ N := by omega
    rw [show (1 - 2 / 3 : F) = 1 / 3 by norm_num]
    rw [show ((2 / 3 : F)) ^ N = 2 ^ N / 3 ^ N by rw [div_pow]]
    rw [show ((1 / 3 : F) / (2 / 3)) = 1 / 2 by norm_num, one_div_pow]
    push_cast
    rw [← Nat.sub_add_cancel hjN, pow_add]
    field_simp
    simp
  rw [List.map_congr_left key]
  have hsum : ∀ L : List V3, (L.map (fun l => ((2 ^ (((N : ℤ) + l.a) / 2).toNat : ℕ) : F) / 3 ^ N)).sum
      = ((L.map (fun s => 2 ^ (((N : ℤ) + s.a) / 2).toNat)).sum : ℕ) / 3 ^ N := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]; ring
  rw [hsum]
  field_simp

end MM33K3

namespace MM33K3

/-- all numerators `numer t, …, numer (t + k - 1)` in one pass over the layers -/
def numAux : ℕ → ℕ → List (V3 × ℕ) → List ℕ
  | 0, _, _ => []
  | k + 1, t, L => wsum L (fun s => 2 ^ (((t : ℤ) + s.a) / 2).toNat) :: numAux k (t + 1) (stepW L)

theorem numAux_eq : ∀ (k t : ℕ), numAux k t (layer t) = (List.range' t k).map numer := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    rw [numAux, show stepW (layer t) = layer (t + 1) from rfl, ih, List.range'_succ]
    rfl

theorem numer_list (N : ℕ) : numAux N 0 [(0, 1)] = (List.range N).map numer := by
  rw [show ([(0, 1)] : List (V3 × ℕ)) = layer 0 from rfl, numAux_eq, List.range_eq_range']

end MM33K3
