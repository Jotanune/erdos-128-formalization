import GreedyM2Data
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace GreedyM2
open SpectralReplay
theorem segment0 : walk graph 2 part0 (initial graph) = some state1 := by decide +kernel
#print axioms segment0
end GreedyM2
