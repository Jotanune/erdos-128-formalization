import Main_ForestOuterRows01
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand01
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows032 : SparseHalfSuite.ForestOuterRows01.rows032.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows036 : SparseHalfSuite.ForestOuterRows01.rows036.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows040 : SparseHalfSuite.ForestOuterRows01.rows040.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows044 : SparseHalfSuite.ForestOuterRows01.rows044.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows048 : SparseHalfSuite.ForestOuterRows01.rows048.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows052 : SparseHalfSuite.ForestOuterRows01.rows052.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows056 : SparseHalfSuite.ForestOuterRows01.rows056.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows060 : SparseHalfSuite.ForestOuterRows01.rows060.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand01
#print axioms SparseHalfSuite.OuterBand01.rows032
#print axioms SparseHalfSuite.OuterBand01.rows036
#print axioms SparseHalfSuite.OuterBand01.rows040
#print axioms SparseHalfSuite.OuterBand01.rows044
#print axioms SparseHalfSuite.OuterBand01.rows048
#print axioms SparseHalfSuite.OuterBand01.rows052
#print axioms SparseHalfSuite.OuterBand01.rows056
#print axioms SparseHalfSuite.OuterBand01.rows060
