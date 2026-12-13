import MM33LB.GCert.Check

/-!
T4's positive certificate for `g(15) ≥ 39`, regenerated with T4's `gsearch 15 25 -1`
(sha256 in certs/SOURCE_P3.txt, equal to T4's NOTES.md). Not committed (size); `reproduce.sh`
regenerates it. Any certificate the checker accepts proves the bound.
-/

namespace NoisyTournament.LB.GCert

def certG15pos : String := include_str "../../certs/g15.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g15_pos_check : checkPos 15 39 (parsePos certG15pos) = true := by native_decide

/-- `39 ≤ g(15)`. -/
theorem g15_ge : 39 ≤ gNR 15 := le_gNR_of_checkPos g15_pos_check

end NoisyTournament.LB.GCert
