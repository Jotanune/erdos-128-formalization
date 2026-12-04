import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls5
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [20,21]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls5
#print axioms SparseHalfSuite.ControlExtrema.Controls5.checked
