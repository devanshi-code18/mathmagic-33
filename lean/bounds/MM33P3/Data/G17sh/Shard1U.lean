import MM33P3.GCert.CountU

/-! Shards 1..1 of the sharded refutation (UInt64 counter) `g17sh` (data: certs/g17sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 1: root claim `f < 36` (top entry -1), 400211 entries. -/
def g17shU1info : String := include_str "../../../certs/g17sh/shard1.info"
def g17shU1tab : InfoTab3 := parseInfoTab3 17 g17shU1info
def g17shU1cert : String := include_str "../../../certs/g17sh/shard1.neg"
def g17shU1root : Array Nat := #[0, 0, 0, 0, 0, 81920, 33792, 83968, 111104, 32768, 32768, 81920, 73728, 65536, 65536, 0, 0]

theorem g17shU1_head : shardHeadOK 36 g17shU1root g17shU1tab.look 400211 = true := by native_decide
theorem g17shU1_part :
    partOKPU 17 g17shU1tab.look 400211 parseNLine32 g17shU1cert 0 400211 = true := by native_decide

theorem g17shU1 : ¬ canReach (extA 17 g17shU1root) 36 :=
  shard_soundU (by norm_num) g17shU1_head [(0, 400211)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g17shU1_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
