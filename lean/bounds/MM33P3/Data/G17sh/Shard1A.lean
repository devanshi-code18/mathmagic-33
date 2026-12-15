import MM33P3.GCert.AllPairs

/-! Shards 1..1 of the sharded refutation (all-pairs counter) `g17sh` (data: certs/g17sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 1: root claim `f < 36` (top entry -1), 400211 entries. -/
def g17shA1info : String := include_str "../../../certs/g17sh/shard1.info"
def g17shA1tab : InfoTab3 := parseInfoTab3 17 g17shA1info
def g17shA1cert : String := include_str "../../../certs/g17sh/shard1.neg"
def g17shA1root : Array Nat := #[0, 0, 0, 0, 0, 81920, 33792, 83968, 111104, 32768, 32768, 81920, 73728, 65536, 65536, 0, 0]

theorem g17shA1_head : shardHeadOK 36 g17shA1root g17shA1tab.look 400211 = true := by native_decide
theorem g17shA1_part :
    partOKPA 17 g17shA1tab.look 400211 parseNLine32 g17shA1cert 0 400211 = true := by native_decide

theorem g17shA1 : ¬ canReach (extA 17 g17shA1root) 36 :=
  shard_soundA (by norm_num) g17shA1_head [(0, 400211)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g17shA1_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
