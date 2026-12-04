import Main_ForestOuterRows02
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand02
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows064 : SparseHalfSuite.ForestOuterRows02.rows064.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows068 : SparseHalfSuite.ForestOuterRows02.rows068.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows072 : SparseHalfSuite.ForestOuterRows02.rows072.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows076 : SparseHalfSuite.ForestOuterRows02.rows076.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows080 : SparseHalfSuite.ForestOuterRows02.rows080.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows084 : SparseHalfSuite.ForestOuterRows02.rows084.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows088 : SparseHalfSuite.ForestOuterRows02.rows088.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows092 : SparseHalfSuite.ForestOuterRows02.rows092.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand02
#print axioms SparseHalfSuite.OuterBand02.rows064
#print axioms SparseHalfSuite.OuterBand02.rows068
#print axioms SparseHalfSuite.OuterBand02.rows072
#print axioms SparseHalfSuite.OuterBand02.rows076
#print axioms SparseHalfSuite.OuterBand02.rows080
#print axioms SparseHalfSuite.OuterBand02.rows084
#print axioms SparseHalfSuite.OuterBand02.rows088
#print axioms SparseHalfSuite.OuterBand02.rows092
