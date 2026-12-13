import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 12 (certs/g12.pos, sha256 in certs/SOURCE.txt). -/
def certG12pos : String := include_str "../../../certs/g12.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g12_pos_check : checkPos 12 28 (parsePos certG12pos) = true := by native_decide

theorem g12_ge : 28 ≤ gNR 12 := le_gNR_of_checkPos g12_pos_check

end NoisyTournament.LB.GCert
