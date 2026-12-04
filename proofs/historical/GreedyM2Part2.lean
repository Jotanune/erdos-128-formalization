import GreedyM2Data
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace GreedyM2
open SpectralReplay
theorem segment2 : walk graph 2 part2 state2 = some state3 := by decide +kernel
#print axioms segment2
end GreedyM2
