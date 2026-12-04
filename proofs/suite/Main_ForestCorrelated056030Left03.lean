import Main_ForestCorrelated056030Data
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.Correlated056030
theorem left03_ok : rawSlabCheck left03 (.centered [0,1,2]) region left .residual bills.base.J bills.base.bias true left02.endAt=true:=by native_decide
end SparseHalfSuite.Correlated056030
#print axioms SparseHalfSuite.Correlated056030.left03_ok
