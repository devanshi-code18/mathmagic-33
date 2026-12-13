import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 30 of 40: entries 6442000 … 6788499. -/
def certG16p30 : String := include_str "../../../certs/split/g16.part30.neg"

/-- Part 30 is accepted (compiled evaluation). -/
theorem g16_part_30 : partOK 16 tabG16.look 10934351 certG16p30 6442000 346500 = true := by native_decide

end NoisyTournament.LB.GCert
