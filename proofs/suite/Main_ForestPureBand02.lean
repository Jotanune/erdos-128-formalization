import Main_ForestPureRows02
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand02
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows064 : SparseHalfSuite.ForestPureRows02.rows064.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows068 : SparseHalfSuite.ForestPureRows02.rows068.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows072 : SparseHalfSuite.ForestPureRows02.rows072.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows076 : SparseHalfSuite.ForestPureRows02.rows076.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows080 : SparseHalfSuite.ForestPureRows02.rows080.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows084 : SparseHalfSuite.ForestPureRows02.rows084.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows088 : SparseHalfSuite.ForestPureRows02.rows088.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows092 : SparseHalfSuite.ForestPureRows02.rows092.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand02
#print axioms SparseHalfSuite.PureBand02.rows064
#print axioms SparseHalfSuite.PureBand02.rows068
#print axioms SparseHalfSuite.PureBand02.rows072
#print axioms SparseHalfSuite.PureBand02.rows076
#print axioms SparseHalfSuite.PureBand02.rows080
#print axioms SparseHalfSuite.PureBand02.rows084
#print axioms SparseHalfSuite.PureBand02.rows088
#print axioms SparseHalfSuite.PureBand02.rows092
