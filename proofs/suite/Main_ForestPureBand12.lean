import Main_ForestPureRows12
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand12
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows384 : SparseHalfSuite.ForestPureRows12.rows384.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand12
#print axioms SparseHalfSuite.PureBand12.rows384
