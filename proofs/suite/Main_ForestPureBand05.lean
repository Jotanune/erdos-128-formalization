import Main_ForestPureRows05
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand05
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows160 : SparseHalfSuite.ForestPureRows05.rows160.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows164 : SparseHalfSuite.ForestPureRows05.rows164.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows168 : SparseHalfSuite.ForestPureRows05.rows168.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows172 : SparseHalfSuite.ForestPureRows05.rows172.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows176 : SparseHalfSuite.ForestPureRows05.rows176.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows180 : SparseHalfSuite.ForestPureRows05.rows180.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows184 : SparseHalfSuite.ForestPureRows05.rows184.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows188 : SparseHalfSuite.ForestPureRows05.rows188.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand05
#print axioms SparseHalfSuite.PureBand05.rows160
#print axioms SparseHalfSuite.PureBand05.rows164
#print axioms SparseHalfSuite.PureBand05.rows168
#print axioms SparseHalfSuite.PureBand05.rows172
#print axioms SparseHalfSuite.PureBand05.rows176
#print axioms SparseHalfSuite.PureBand05.rows180
#print axioms SparseHalfSuite.PureBand05.rows184
#print axioms SparseHalfSuite.PureBand05.rows188
