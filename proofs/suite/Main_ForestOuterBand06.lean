import Main_ForestOuterRows06
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand06
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows192 : SparseHalfSuite.ForestOuterRows06.rows192.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows196 : SparseHalfSuite.ForestOuterRows06.rows196.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand06
#print axioms SparseHalfSuite.OuterBand06.rows192
#print axioms SparseHalfSuite.OuterBand06.rows196
