import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 4 of 40: entries 376000 … 500999. -/
def certG16p4 : String := include_str "../../../certs/split/g16.part4.neg"

/-- Part 4 is accepted (compiled evaluation). -/
theorem g16_part_4 : partOK 16 tabG16.look 10934351 certG16p4 376000 125000 = true := by native_decide

end NoisyTournament.LB.GCert
