import Main_RepairedModeData
namespace SparseHalfSuite.RepairedPhysical
open SpectralReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000 in
theorem scale_f : R4.cover graph boxes (4*unitScale) (8*unitScale) 19=true := by decide +kernel
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.scale_f
