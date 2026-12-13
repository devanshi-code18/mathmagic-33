import P3Core.Split
import MM33P3.Data.G11S.Info

namespace NoisyTournament.LB.GCert

/-- Part 1 of 3: entries 1032 … 2063. -/
def certG11p1 : String := include_str "../../../certs/split/g11.part1.neg"

/-- Part 1 is accepted (compiled evaluation). -/
theorem g11_part_1 : partOK 11 tabG11.look 3096 certG11p1 1032 1032 = true := by native_decide

end NoisyTournament.LB.GCert
