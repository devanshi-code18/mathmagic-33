import MM33LC.More
import MM33LC.EightFast

namespace MM33LC
open NoisyTournament

private theorem exact_of_upper (k d e : ℕ) (hk : 2 ≤ k) (hs : S k = d)
    (hu : liarNumber k e ≤ k*e+d) : liarNumber k e = k*e+d := by
  have hlo := Bridge.liar_lower k e hk
  rw [Bridge.shared_sortingNumber_eq hk, hs] at hlo
  exact Nat.le_antisymm hu hlo

/-- The checked all-budget upper bounds match the universal lower bound through K=8. -/
theorem liar_exact_five_through_eight (e : ℕ) :
    liarNumber 5 e = 5*e+7 ∧ liarNumber 6 e = 6*e+10 ∧
    liarNumber 7 e = 7*e+13 ∧ liarNumber 8 e = 8*e+16 :=
  ⟨exact_of_upper 5 7 e (by decide) S5 (liar_five_upper e),
   exact_of_upper 6 10 e (by decide) S6 (liar_six_upper e),
   exact_of_upper 7 13 e (by decide) S7 (liar_seven_upper e),
   exact_of_upper 8 16 e (by decide) S8 (liar_eight_upper e)⟩

end MM33LC
