import MM33LB.GCert.Data.G3Pos
import MM33LB.GCert.Data.G4Pos
import MM33LB.GCert.Data.G5Pos
import MM33LB.GCert.Data.G6Pos
import MM33LB.GCert.Data.G7Pos
import MM33LB.GCert.Data.G8Pos
import MM33LB.GCert.Data.G9Pos
import MM33LB.GCert.Data.G10Pos
import MM33LB.GCert.Data.G11Pos
import MM33LB.GCert.Data.G12Pos
import MM33LB.GCert.Data.G7Neg
import MM33LB.GCert.Data.G8Neg
import MM33LB.GCert.Data.G11Neg
import MM33LB.GCert.Data.G13Pos
import MM33LB.GCert.Data.G13Neg

/-!
# The values `g(2), …, g(12)`

Lower bounds: T4's positive certificates, accepted by the verified checker `checkPos`
(soundness `checkPos_sound`). Upper bounds: `2^g(K) ≤ K!` (`two_pow_gNR_le`) for
`K ∈ {2,3,4,5,6,9,10,12}`, and T4's negative certificates accepted by `checkNeg`
(soundness `checkNeg_sound`) for `K ∈ {7, 8, 11}`.
-/

namespace NoisyTournament.LB.GCert

open Finset

theorem g2_ge : 1 ≤ gNR 2 := by
  apply canReach_univ_iff.1
  apply canReach_one_of_two_le_card
  simp [Finset.card_univ, Fintype.card_perm]

theorem gValues :
    gNR 2 = 1 ∧ gNR 3 = 2 ∧ gNR 4 = 4 ∧ gNR 5 = 6 ∧ gNR 6 = 9 ∧ gNR 7 = 11 ∧ gNR 8 = 14 ∧
      gNR 9 = 18 ∧ gNR 10 = 21 ∧ gNR 11 = 24 ∧ gNR 12 = 28 := by
  have u2 : gNR 2 < 2 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u3 : gNR 3 < 3 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u4 : gNR 4 < 5 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u5 : gNR 5 < 7 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u6 : gNR 6 < 10 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u9 : gNR 9 < 19 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u10 : gNR 10 < 22 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have u12 : gNR 12 < 29 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  have := g2_ge; have := g3_ge; have := g4_ge; have := g5_ge; have := g6_ge; have := g7_ge
  have := g8_ge; have := g9_ge; have := g10_ge; have := g11_ge; have := g12_ge
  have := g7_lt; have := g8_lt; have := g11_lt
  omega

/-- `K = 13`: `31 ≤ g(13) ≤ 32` (lower bound: T4's 46689-entry certificate; upper bound: counting). -/
theorem g13_bounds : 31 ≤ gNR 13 ∧ gNR 13 ≤ 32 := ⟨g13_ge, g13_le⟩

/-- `g(13) = 31`: lower bound from the positive certificate, upper bound from the 5,018,032-entry
refutation certificate, checked in 6 interleaved chunks (`g13_lt`). -/
theorem g13_eq : gNR 13 = 31 := by
  have := g13_ge; have := g13_lt; omega

/-- **The values `g(2), …, g(13)`.** -/
theorem gValues_2_13 :
    gNR 2 = 1 ∧ gNR 3 = 2 ∧ gNR 4 = 4 ∧ gNR 5 = 6 ∧ gNR 6 = 9 ∧ gNR 7 = 11 ∧ gNR 8 = 14 ∧
      gNR 9 = 18 ∧ gNR 10 = 21 ∧ gNR 11 = 24 ∧ gNR 12 = 28 ∧ gNR 13 = 31 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := gValues
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, g13_eq⟩

end NoisyTournament.LB.GCert
