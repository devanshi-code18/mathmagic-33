/-!
T4's refutation certificate for `g(13) ≥ 32` (5,018,032 entries, 1.6 GB), regenerated with T4's
`gsearch 13 26 -1` (sha256 e307c0faa28747f2a066be53af130de186b1526329f5b0c65627a59e779e8163,
also accepted by T4's `vcheck`). Not committed (size); `reproduce.sh` regenerates it.
-/

namespace NoisyTournament.LB.GCert

def certG13neg : String := include_str "../../../certs/g13.neg"

end NoisyTournament.LB.GCert
