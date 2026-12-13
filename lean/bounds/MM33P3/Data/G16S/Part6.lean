import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 6 of 40: entries 651000 … 802499. -/
def certG16p6 : String := include_str "../../../certs/split/g16.part6.neg"

/-- Part 6 is accepted (compiled evaluation). -/
theorem g16_part_6 : partOK 16 tabG16.look 10934351 certG16p6 651000 151500 = true := by native_decide

end NoisyTournament.LB.GCert
