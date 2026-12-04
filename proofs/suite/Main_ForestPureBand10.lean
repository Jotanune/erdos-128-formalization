import Main_ForestPureRows10
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand10
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows320 : SparseHalfSuite.ForestPureRows10.rows320.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows324 : SparseHalfSuite.ForestPureRows10.rows324.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows328 : SparseHalfSuite.ForestPureRows10.rows328.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows332 : SparseHalfSuite.ForestPureRows10.rows332.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows336 : SparseHalfSuite.ForestPureRows10.rows336.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows340 : SparseHalfSuite.ForestPureRows10.rows340.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows344 : SparseHalfSuite.ForestPureRows10.rows344.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows348 : SparseHalfSuite.ForestPureRows10.rows348.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand10
#print axioms SparseHalfSuite.PureBand10.rows320
#print axioms SparseHalfSuite.PureBand10.rows324
#print axioms SparseHalfSuite.PureBand10.rows328
#print axioms SparseHalfSuite.PureBand10.rows332
#print axioms SparseHalfSuite.PureBand10.rows336
#print axioms SparseHalfSuite.PureBand10.rows340
#print axioms SparseHalfSuite.PureBand10.rows344
#print axioms SparseHalfSuite.PureBand10.rows348
