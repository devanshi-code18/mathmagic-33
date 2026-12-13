import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 32 of 40: entries 7130500 … 7517999. -/
def certG16p32 : String := include_str "../../../certs/split/g16.part32.neg"

/-- Part 32 is accepted (compiled evaluation). -/
theorem g16_part_32 : partOK 16 tabG16.look 10934351 certG16p32 7130500 387500 = true := by native_decide

end NoisyTournament.LB.GCert
