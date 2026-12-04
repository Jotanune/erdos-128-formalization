import Main_RepairedModeData
namespace SparseHalfSuite.RepairedPhysical
open SpectralReplay
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000 in
theorem scale_c : R4.cover graph boxes (unitScale/2) unitScale 16=true := by decide +kernel
end SparseHalfSuite.RepairedPhysical
#print axioms SparseHalfSuite.RepairedPhysical.scale_c
