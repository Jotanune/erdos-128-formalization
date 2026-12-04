import Main_ForestPureRows03
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand03
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows096 : SparseHalfSuite.ForestPureRows03.rows096.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows100 : SparseHalfSuite.ForestPureRows03.rows100.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows104 : SparseHalfSuite.ForestPureRows03.rows104.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows108 : SparseHalfSuite.ForestPureRows03.rows108.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows112 : SparseHalfSuite.ForestPureRows03.rows112.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows116 : SparseHalfSuite.ForestPureRows03.rows116.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows120 : SparseHalfSuite.ForestPureRows03.rows120.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows124 : SparseHalfSuite.ForestPureRows03.rows124.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand03
#print axioms SparseHalfSuite.PureBand03.rows096
#print axioms SparseHalfSuite.PureBand03.rows100
#print axioms SparseHalfSuite.PureBand03.rows104
#print axioms SparseHalfSuite.PureBand03.rows108
#print axioms SparseHalfSuite.PureBand03.rows112
#print axioms SparseHalfSuite.PureBand03.rows116
#print axioms SparseHalfSuite.PureBand03.rows120
#print axioms SparseHalfSuite.PureBand03.rows124
