import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls2
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [10,11,12]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by decide +kernel
end SparseHalfSuite.ControlExtrema.Controls2
#print axioms SparseHalfSuite.ControlExtrema.Controls2.checked
