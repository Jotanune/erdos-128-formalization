import Main_ForestPureRows11
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand11
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows352 : SparseHalfSuite.ForestPureRows11.rows352.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows356 : SparseHalfSuite.ForestPureRows11.rows356.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows360 : SparseHalfSuite.ForestPureRows11.rows360.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows364 : SparseHalfSuite.ForestPureRows11.rows364.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows368 : SparseHalfSuite.ForestPureRows11.rows368.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows372 : SparseHalfSuite.ForestPureRows11.rows372.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows376 : SparseHalfSuite.ForestPureRows11.rows376.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows380 : SparseHalfSuite.ForestPureRows11.rows380.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand11
#print axioms SparseHalfSuite.PureBand11.rows352
#print axioms SparseHalfSuite.PureBand11.rows356
#print axioms SparseHalfSuite.PureBand11.rows360
#print axioms SparseHalfSuite.PureBand11.rows364
#print axioms SparseHalfSuite.PureBand11.rows368
#print axioms SparseHalfSuite.PureBand11.rows372
#print axioms SparseHalfSuite.PureBand11.rows376
#print axioms SparseHalfSuite.PureBand11.rows380
