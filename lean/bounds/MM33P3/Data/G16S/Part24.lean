import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 24 of 40: entries 4558500 … 4857999. -/
def certG16p24 : String := include_str "../../../certs/split/g16.part24.neg"

/-- Part 24 is accepted (compiled evaluation). -/
theorem g16_part_24 : partOK 16 tabG16.look 10934351 certG16p24 4558500 299500 = true := by native_decide

end NoisyTournament.LB.GCert
