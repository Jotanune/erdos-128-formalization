import Main_ForestOuterRows04
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand04
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows128 : SparseHalfSuite.ForestOuterRows04.rows128.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows132 : SparseHalfSuite.ForestOuterRows04.rows132.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows136 : SparseHalfSuite.ForestOuterRows04.rows136.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows140 : SparseHalfSuite.ForestOuterRows04.rows140.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows144 : SparseHalfSuite.ForestOuterRows04.rows144.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows148 : SparseHalfSuite.ForestOuterRows04.rows148.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows152 : SparseHalfSuite.ForestOuterRows04.rows152.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows156 : SparseHalfSuite.ForestOuterRows04.rows156.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand04
#print axioms SparseHalfSuite.OuterBand04.rows128
#print axioms SparseHalfSuite.OuterBand04.rows132
#print axioms SparseHalfSuite.OuterBand04.rows136
#print axioms SparseHalfSuite.OuterBand04.rows140
#print axioms SparseHalfSuite.OuterBand04.rows144
#print axioms SparseHalfSuite.OuterBand04.rows148
#print axioms SparseHalfSuite.OuterBand04.rows152
#print axioms SparseHalfSuite.OuterBand04.rows156
