import MM33LB.GCert.Check

/-!
T4's positive certificate for `g(14) ≥ 35`, regenerated with T4's `gsearch 14 25 -1`
(sha256 in certs/SOURCE_P3.txt, equal to T4's NOTES.md). Not committed (size); `reproduce.sh`
regenerates it. Any certificate the checker accepts proves the bound.
-/

namespace NoisyTournament.LB.GCert

def certG14pos : String := include_str "../../certs/g14.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g14_pos_check : checkPos 14 35 (parsePos certG14pos) = true := by native_decide

/-- `35 ≤ g(14)`. -/
theorem g14_ge : 35 ≤ gNR 14 := le_gNR_of_checkPos g14_pos_check

end NoisyTournament.LB.GCert
