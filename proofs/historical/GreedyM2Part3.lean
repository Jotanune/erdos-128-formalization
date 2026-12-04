import GreedyM2Data
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace GreedyM2
open SpectralReplay
theorem segment3 : walk graph 2 part3 state3 = some state4 := by decide +kernel
#print axioms segment3
end GreedyM2
