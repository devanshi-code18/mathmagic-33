import Q2Core.PSplit
import Q2.Data.g16h.Info

namespace NoisyTournament.LB.GCert

def certG16hp1 : String := include_str "../../../certs/q2/g16h/part1.pos"

/-- Part 1: entries 57234 … 114467 (compiled evaluation). -/
theorem g16h_part_1 : pPartOK 16 tabG16h.look 1373610 certG16hp1 57234 57234 = true := by native_decide

end NoisyTournament.LB.GCert
