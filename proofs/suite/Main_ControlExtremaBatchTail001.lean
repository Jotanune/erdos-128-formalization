import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Last1
open SparseHalfSuite.ControlExtrema
def ids : List Fixed059.data.Sites := [10,11,12,13,14,15,16,17]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all Fixed059.data.pivot=true := by native_decide
end SparseHalfSuite.ControlExtrema.Last1
#print axioms SparseHalfSuite.ControlExtrema.Last1.checked
