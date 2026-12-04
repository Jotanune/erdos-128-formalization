import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Last2
open SparseHalfSuite.ControlExtrema
def ids : List Fixed059.data.Sites := [18,19,20,21,22]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all Fixed059.data.pivot=true := by native_decide
end SparseHalfSuite.ControlExtrema.Last2
#print axioms SparseHalfSuite.ControlExtrema.Last2.checked
