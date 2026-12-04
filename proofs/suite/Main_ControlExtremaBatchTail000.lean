import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Last0
open SparseHalfSuite.ControlExtrema
def ids : List Fixed059.data.Sites := [1,2,3,4,5,6,7,8,9]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all Fixed059.data.pivot=true := by native_decide
end SparseHalfSuite.ControlExtrema.Last0
#print axioms SparseHalfSuite.ControlExtrema.Last0.checked
