import Main_ForestOuterRows00
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.OuterBand00
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows000 : SparseHalfSuite.ForestOuterRows00.rows000.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows004 : SparseHalfSuite.ForestOuterRows00.rows004.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows008 : SparseHalfSuite.ForestOuterRows00.rows008.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows012 : SparseHalfSuite.ForestOuterRows00.rows012.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows016 : SparseHalfSuite.ForestOuterRows00.rows016.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows020 : SparseHalfSuite.ForestOuterRows00.rows020.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows024 : SparseHalfSuite.ForestOuterRows00.rows024.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
theorem rows028 : SparseHalfSuite.ForestOuterRows00.rows028.all (fun b : OuterRecord=>b.excludes bandBottom && decide (b.zl≤b.zh))=true := by decide +kernel
end SparseHalfSuite.OuterBand00
#print axioms SparseHalfSuite.OuterBand00.rows000
#print axioms SparseHalfSuite.OuterBand00.rows004
#print axioms SparseHalfSuite.OuterBand00.rows008
#print axioms SparseHalfSuite.OuterBand00.rows012
#print axioms SparseHalfSuite.OuterBand00.rows016
#print axioms SparseHalfSuite.OuterBand00.rows020
#print axioms SparseHalfSuite.OuterBand00.rows024
#print axioms SparseHalfSuite.OuterBand00.rows028
