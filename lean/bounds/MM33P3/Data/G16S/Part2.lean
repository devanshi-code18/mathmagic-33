import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 2 of 40: entries 147500 … 251499. -/
def certG16p2 : String := include_str "../../../certs/split/g16.part2.neg"

/-- Part 2 is accepted (compiled evaluation). -/
theorem g16_part_2 : partOK 16 tabG16.look 10934351 certG16p2 147500 104000 = true := by native_decide

end NoisyTournament.LB.GCert
