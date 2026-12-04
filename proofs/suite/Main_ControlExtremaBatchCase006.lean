import Main_ControlExtremaBatchData
namespace SparseHalfSuite.ControlExtrema.Fixed006
open SparseHalfSuite.ControlExtrema
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem certified : data.accepted=true := by decide +kernel
theorem exact_fraction : data.betaValue=(143:ℝ)/10000 := TableRow.price_from_packet data certified
end SparseHalfSuite.ControlExtrema.Fixed006
#print axioms SparseHalfSuite.ControlExtrema.Fixed006.certified
#print axioms SparseHalfSuite.ControlExtrema.Fixed006.exact_fraction
