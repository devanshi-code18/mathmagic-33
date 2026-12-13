import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 29 of 40: entries 6096000 … 6441999. -/
def certG16p29 : String := include_str "../../../certs/split/g16.part29.neg"

/-- Part 29 is accepted (compiled evaluation). -/
theorem g16_part_29 : partOK 16 tabG16.look 10934351 certG16p29 6096000 346000 = true := by native_decide

end NoisyTournament.LB.GCert
