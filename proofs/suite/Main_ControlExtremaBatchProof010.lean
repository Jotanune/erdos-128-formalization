import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls10
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [32,33,35,36,37,38]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls10
#print axioms SparseHalfSuite.ControlExtrema.Controls10.checked
