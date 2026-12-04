import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls14
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [54,55,56,57,58]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls14
#print axioms SparseHalfSuite.ControlExtrema.Controls14.checked
