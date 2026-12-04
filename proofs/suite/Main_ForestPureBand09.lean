import Main_ForestPureRows09
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand09
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows288 : SparseHalfSuite.ForestPureRows09.rows288.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows292 : SparseHalfSuite.ForestPureRows09.rows292.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows296 : SparseHalfSuite.ForestPureRows09.rows296.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows300 : SparseHalfSuite.ForestPureRows09.rows300.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows304 : SparseHalfSuite.ForestPureRows09.rows304.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows308 : SparseHalfSuite.ForestPureRows09.rows308.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows312 : SparseHalfSuite.ForestPureRows09.rows312.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows316 : SparseHalfSuite.ForestPureRows09.rows316.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand09
#print axioms SparseHalfSuite.PureBand09.rows288
#print axioms SparseHalfSuite.PureBand09.rows292
#print axioms SparseHalfSuite.PureBand09.rows296
#print axioms SparseHalfSuite.PureBand09.rows300
#print axioms SparseHalfSuite.PureBand09.rows304
#print axioms SparseHalfSuite.PureBand09.rows308
#print axioms SparseHalfSuite.PureBand09.rows312
#print axioms SparseHalfSuite.PureBand09.rows316
