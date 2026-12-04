import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls13
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [48,49,50,51,52,53]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls13
#print axioms SparseHalfSuite.ControlExtrema.Controls13.checked
