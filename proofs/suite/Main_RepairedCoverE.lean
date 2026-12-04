import Main_RepairedModeData
namespace SparseHalfSuite.RepairedPhysical
open SpectralReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000 in
theorem scale_e : R4.cover graph boxes (2*unitScale) (4*unitScale) 18=true := by decide +kernel
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.scale_e
