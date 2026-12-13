import MM33LC.Bridge
import MM33LC.SmallSort

namespace MM33LC
open NoisyTournament

/-- The exact noiseless sorting depths for two through eight players. -/
theorem shared_sorting_depths :
    sortingNumber 2 = 1 ∧ sortingNumber 3 = 3 ∧ sortingNumber 4 = 5 ∧
    sortingNumber 5 = 7 ∧ sortingNumber 6 = 10 ∧ sortingNumber 7 = 13 ∧
    sortingNumber 8 = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Bridge.shared_sortingNumber_eq (by decide), S2]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S3]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S4]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S5]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S6]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S7]
  · rw [Bridge.shared_sortingNumber_eq (by decide), S8]

/-- The per-instance exact noiseless result for three players, with no compiled evaluation. -/
theorem shared_S3 : sortingNumber 3 = 3 := by
  rw [Bridge.shared_sortingNumber_eq (by decide), S3]

end MM33LC
