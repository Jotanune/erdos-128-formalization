import Main_RepairedModeData
namespace SparseHalfSuite.RepairedPhysical
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000 in
theorem mode_data : modeData=true := by decide +kernel
#print axioms SparseHalfSuite.RepairedPhysical.mode_data
end SparseHalfSuite.RepairedPhysical
