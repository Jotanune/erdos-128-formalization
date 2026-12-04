import Main_ForestOuterRows05
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand05
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows160 : SparseHalfSuite.ForestOuterRows05.rows160.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows164 : SparseHalfSuite.ForestOuterRows05.rows164.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows168 : SparseHalfSuite.ForestOuterRows05.rows168.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows172 : SparseHalfSuite.ForestOuterRows05.rows172.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows176 : SparseHalfSuite.ForestOuterRows05.rows176.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows180 : SparseHalfSuite.ForestOuterRows05.rows180.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows184 : SparseHalfSuite.ForestOuterRows05.rows184.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows188 : SparseHalfSuite.ForestOuterRows05.rows188.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand05
#print axioms SparseHalfSuite.OuterBand05.rows160
#print axioms SparseHalfSuite.OuterBand05.rows164
#print axioms SparseHalfSuite.OuterBand05.rows168
#print axioms SparseHalfSuite.OuterBand05.rows172
#print axioms SparseHalfSuite.OuterBand05.rows176
#print axioms SparseHalfSuite.OuterBand05.rows180
#print axioms SparseHalfSuite.OuterBand05.rows184
#print axioms SparseHalfSuite.OuterBand05.rows188
