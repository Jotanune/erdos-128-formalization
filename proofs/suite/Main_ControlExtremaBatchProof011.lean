import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls11
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [39,40,41,42,43]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls11
#print axioms SparseHalfSuite.ControlExtrema.Controls11.checked
