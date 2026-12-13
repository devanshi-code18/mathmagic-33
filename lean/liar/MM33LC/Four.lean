import MM33LC.MaskData4

namespace MM33LC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_four : MaskCert.check MaskCert.Data4.rows 5 = true := by decide

/-- For any lie budget, the optimum exact horizon for four players is `4e+5`. -/
theorem liar_four (e : ℕ) : NoisyTournament.liarNumber 4 e = 4*e+5 := by
  have hlo := Bridge.liar_lower 4 e (by decide)
  rw [Bridge.shared_sortingNumber_eq (by decide), S4] at hlo
  apply Nat.le_antisymm _ hlo
  rw [Bridge.shared_liarNumber_eq (by decide)]
  exact MaskCert.sound (by decide) cert_four e

end MM33LC
