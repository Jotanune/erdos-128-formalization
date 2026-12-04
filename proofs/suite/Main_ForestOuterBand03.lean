import Main_ForestOuterRows03
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand03
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows096 : SparseHalfSuite.ForestOuterRows03.rows096.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows100 : SparseHalfSuite.ForestOuterRows03.rows100.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows104 : SparseHalfSuite.ForestOuterRows03.rows104.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows108 : SparseHalfSuite.ForestOuterRows03.rows108.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows112 : SparseHalfSuite.ForestOuterRows03.rows112.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows116 : SparseHalfSuite.ForestOuterRows03.rows116.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows120 : SparseHalfSuite.ForestOuterRows03.rows120.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows124 : SparseHalfSuite.ForestOuterRows03.rows124.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand03
#print axioms SparseHalfSuite.OuterBand03.rows096
#print axioms SparseHalfSuite.OuterBand03.rows100
#print axioms SparseHalfSuite.OuterBand03.rows104
#print axioms SparseHalfSuite.OuterBand03.rows108
#print axioms SparseHalfSuite.OuterBand03.rows112
#print axioms SparseHalfSuite.OuterBand03.rows116
#print axioms SparseHalfSuite.OuterBand03.rows120
#print axioms SparseHalfSuite.OuterBand03.rows124
