import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 36 of 40: entries 8748500 … 9210499. -/
def certG16p36 : String := include_str "../../../certs/split/g16.part36.neg"

/-- Part 36 is accepted (compiled evaluation). -/
theorem g16_part_36 : partOK 16 tabG16.look 10934351 certG16p36 8748500 462000 = true := by native_decide

end NoisyTournament.LB.GCert
