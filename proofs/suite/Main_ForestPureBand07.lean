import Main_ForestPureRows07
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand07
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows224 : SparseHalfSuite.ForestPureRows07.rows224.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows228 : SparseHalfSuite.ForestPureRows07.rows228.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows232 : SparseHalfSuite.ForestPureRows07.rows232.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows236 : SparseHalfSuite.ForestPureRows07.rows236.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows240 : SparseHalfSuite.ForestPureRows07.rows240.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows244 : SparseHalfSuite.ForestPureRows07.rows244.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows248 : SparseHalfSuite.ForestPureRows07.rows248.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows252 : SparseHalfSuite.ForestPureRows07.rows252.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand07
#print axioms SparseHalfSuite.PureBand07.rows224
#print axioms SparseHalfSuite.PureBand07.rows228
#print axioms SparseHalfSuite.PureBand07.rows232
#print axioms SparseHalfSuite.PureBand07.rows236
#print axioms SparseHalfSuite.PureBand07.rows240
#print axioms SparseHalfSuite.PureBand07.rows244
#print axioms SparseHalfSuite.PureBand07.rows248
#print axioms SparseHalfSuite.PureBand07.rows252
