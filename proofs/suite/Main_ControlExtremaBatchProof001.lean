import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls1
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [8]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by decide +kernel
end SparseHalfSuite.ControlExtrema.Controls1
#print axioms SparseHalfSuite.ControlExtrema.Controls1.checked
