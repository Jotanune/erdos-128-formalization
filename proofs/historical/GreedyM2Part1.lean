import GreedyM2Data
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace GreedyM2
open SpectralReplay
theorem segment1 : walk graph 2 part1 state1 = some state2 := by decide +kernel
#print axioms segment1
end GreedyM2
