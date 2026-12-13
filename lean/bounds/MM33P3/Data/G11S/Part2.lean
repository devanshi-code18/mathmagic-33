import P3Core.Split
import MM33P3.Data.G11S.Info

namespace NoisyTournament.LB.GCert

/-- Part 2 of 3: entries 2064 … 3095. -/
def certG11p2 : String := include_str "../../../certs/split/g11.part2.neg"

/-- Part 2 is accepted (compiled evaluation). -/
theorem g11_part_2 : partOK 11 tabG11.look 3096 certG11p2 2064 1032 = true := by native_decide

end NoisyTournament.LB.GCert
