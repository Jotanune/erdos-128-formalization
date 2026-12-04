import Main_RepairedModeData
namespace SparseHalfSuite.RepairedPhysical
open SpectralReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000 in
theorem scale_b : R4.cover graph boxes (unitScale/4) (unitScale/2) 15=true := by decide +kernel
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.scale_b
