import Main_ControlExtremaBatchSelect
namespace SparseHalfSuite.ControlExtrema.Controls0
open SparseHalfSuite.ControlExtrema
def ids : List (Fin 60) := [0,1,2,3,4,5,7,9,25,34]
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem checked : ids.all (fun i=>(fixedControl i).accepted)=true := by decide +kernel
end SparseHalfSuite.ControlExtrema.Controls0
#print axioms SparseHalfSuite.ControlExtrema.Controls0.checked
