import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 23 of 40: entries 4262000 … 4558499. -/
def certG16p23 : String := include_str "../../../certs/split/g16.part23.neg"

/-- Part 23 is accepted (compiled evaluation). -/
theorem g16_part_23 : partOK 16 tabG16.look 10934351 certG16p23 4262000 296500 = true := by native_decide

end NoisyTournament.LB.GCert
