import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 8 of 40: entries 953500 … 1131999. -/
def certG16p8 : String := include_str "../../../certs/split/g16.part8.neg"

/-- Part 8 is accepted (compiled evaluation). -/
theorem g16_part_8 : partOK 16 tabG16.look 10934351 certG16p8 953500 178500 = true := by native_decide

end NoisyTournament.LB.GCert
