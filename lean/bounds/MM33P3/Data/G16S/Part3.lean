import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 3 of 40: entries 251500 … 375999. -/
def certG16p3 : String := include_str "../../../certs/split/g16.part3.neg"

/-- Part 3 is accepted (compiled evaluation). -/
theorem g16_part_3 : partOK 16 tabG16.look 10934351 certG16p3 251500 124500 = true := by native_decide

end NoisyTournament.LB.GCert
