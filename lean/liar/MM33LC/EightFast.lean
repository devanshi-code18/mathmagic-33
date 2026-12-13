import MM33LCEval.FastPacked
import MM33LC.Four

namespace MM33LC

-- The raw data is reconstructed losslessly from the bundled Zstandard file.
private def data8 : ByteArray := (include_str "masks/K8.packed").toUTF8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem cert_eight : FastPacked.check 7 data8 16 = true := by native_decide

/-- The eight-player all-budget upper bound in the shared exact-horizon model. -/
theorem liar_eight_upper (e : ℕ) : NoisyTournament.liarNumber 8 e ≤ 8*e+16 := by
  rw [Bridge.shared_liarNumber_eq (by decide)]
  exact FastPacked.sound (by decide) cert_eight e

end MM33LC
