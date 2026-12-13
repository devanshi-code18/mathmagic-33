import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 11 (certs/g11.pos, sha256 in certs/SOURCE.txt). -/
def certG11pos : String := include_str "../../../certs/g11.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g11_pos_check : checkPos 11 24 (parsePos certG11pos) = true := by native_decide

theorem g11_ge : 24 ≤ gNR 11 := le_gNR_of_checkPos g11_pos_check

end NoisyTournament.LB.GCert
