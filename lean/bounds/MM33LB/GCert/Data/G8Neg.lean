import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's negative certificate for K = 8 (certs/g8.neg, sha256 in certs/SOURCE.txt). -/
def certG8neg : String := include_str "../../../certs/g8.neg"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g8_neg_check : checkNeg 8 15 (parseNeg certG8neg) = true := by native_decide

theorem g8_lt : gNR 8 < 15 := gNR_lt_of_checkNeg g8_neg_check

end NoisyTournament.LB.GCert
