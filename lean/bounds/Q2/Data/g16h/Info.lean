import Q2Core.PSplit

namespace NoisyTournament.LB.GCert

/-- Info table of the split positive certificate `g16h` (1373610 entries, K = 16). -/
def tabG16h : InfoTab3 := parseInfoTab3 16 (include_str "../../../certs/q2/g16h/info.txt")

end NoisyTournament.LB.GCert
