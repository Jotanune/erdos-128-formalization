import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls12
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [44,45,46,47]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls12
#print axioms SparseHalfSuite.ControlExtrema.Controls12.checked
