import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls6
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [22,23]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by native_decide
end SparseHalfSuite.ControlExtrema.Controls6
#print axioms SparseHalfSuite.ControlExtrema.Controls6.checked
