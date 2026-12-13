import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 9 of 40: entries 1132000 … 1310999. -/
def certG16p9 : String := include_str "../../../certs/split/g16.part9.neg"

/-- Part 9 is accepted (compiled evaluation). -/
theorem g16_part_9 : partOK 16 tabG16.look 10934351 certG16p9 1132000 179000 = true := by native_decide

end NoisyTournament.LB.GCert
