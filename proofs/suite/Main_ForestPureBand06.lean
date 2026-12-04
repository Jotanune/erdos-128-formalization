import Main_ForestPureRows06
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand06
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows192 : SparseHalfSuite.ForestPureRows06.rows192.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows196 : SparseHalfSuite.ForestPureRows06.rows196.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows200 : SparseHalfSuite.ForestPureRows06.rows200.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows204 : SparseHalfSuite.ForestPureRows06.rows204.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows208 : SparseHalfSuite.ForestPureRows06.rows208.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows212 : SparseHalfSuite.ForestPureRows06.rows212.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows216 : SparseHalfSuite.ForestPureRows06.rows216.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows220 : SparseHalfSuite.ForestPureRows06.rows220.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand06
#print axioms SparseHalfSuite.PureBand06.rows192
#print axioms SparseHalfSuite.PureBand06.rows196
#print axioms SparseHalfSuite.PureBand06.rows200
#print axioms SparseHalfSuite.PureBand06.rows204
#print axioms SparseHalfSuite.PureBand06.rows208
#print axioms SparseHalfSuite.PureBand06.rows212
#print axioms SparseHalfSuite.PureBand06.rows216
#print axioms SparseHalfSuite.PureBand06.rows220
