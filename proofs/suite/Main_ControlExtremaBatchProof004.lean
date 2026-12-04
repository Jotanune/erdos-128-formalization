import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls4
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [14,15,16,17,18,19]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls4
#print axioms SparseHalfSuite.ControlExtrema.Controls4.checked
