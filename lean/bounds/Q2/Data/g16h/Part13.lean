import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp13 : String := include_str "../../../certs/q2/g16h/part13.pos"

/-- Part 13: entries 744042 … 801275 (compiled evaluation). -/
theorem g16h_part_13 : pPartOK 16 tabG16h.look 1373610 certG16hp13 744042 57234 = true := by native_decide

end NoisyTournament.LB.GCert
