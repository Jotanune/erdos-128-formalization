import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls3
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [13]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by decide +kernel
end SparseHalfSuite.ControlExtrema.Controls3
#print axioms SparseHalfSuite.ControlExtrema.Controls3.checked
