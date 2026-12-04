import Main_ForestPureRows08
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand08
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows256 : SparseHalfSuite.ForestPureRows08.rows256.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows260 : SparseHalfSuite.ForestPureRows08.rows260.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows264 : SparseHalfSuite.ForestPureRows08.rows264.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows268 : SparseHalfSuite.ForestPureRows08.rows268.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows272 : SparseHalfSuite.ForestPureRows08.rows272.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows276 : SparseHalfSuite.ForestPureRows08.rows276.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows280 : SparseHalfSuite.ForestPureRows08.rows280.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows284 : SparseHalfSuite.ForestPureRows08.rows284.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand08
#print axioms SparseHalfSuite.PureBand08.rows256
#print axioms SparseHalfSuite.PureBand08.rows260
#print axioms SparseHalfSuite.PureBand08.rows264
#print axioms SparseHalfSuite.PureBand08.rows268
#print axioms SparseHalfSuite.PureBand08.rows272
#print axioms SparseHalfSuite.PureBand08.rows276
#print axioms SparseHalfSuite.PureBand08.rows280
#print axioms SparseHalfSuite.PureBand08.rows284
