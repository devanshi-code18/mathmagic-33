import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 4 (certs/g4.pos, sha256 in certs/SOURCE.txt). -/
def certG4pos : String := include_str "../../../certs/g4.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g4_pos_check : checkPos 4 4 (parsePos certG4pos) = true := by native_decide

theorem g4_ge : 4 ≤ gNR 4 := le_gNR_of_checkPos g4_pos_check

end NoisyTournament.LB.GCert
