import Main_ForestPureRows00
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand00
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows000 : SparseHalfSuite.ForestPureRows00.rows000.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows004 : SparseHalfSuite.ForestPureRows00.rows004.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows008 : SparseHalfSuite.ForestPureRows00.rows008.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows012 : SparseHalfSuite.ForestPureRows00.rows012.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows016 : SparseHalfSuite.ForestPureRows00.rows016.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows020 : SparseHalfSuite.ForestPureRows00.rows020.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows024 : SparseHalfSuite.ForestPureRows00.rows024.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows028 : SparseHalfSuite.ForestPureRows00.rows028.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand00
#print axioms SparseHalfSuite.PureBand00.rows000
#print axioms SparseHalfSuite.PureBand00.rows004
#print axioms SparseHalfSuite.PureBand00.rows008
#print axioms SparseHalfSuite.PureBand00.rows012
#print axioms SparseHalfSuite.PureBand00.rows016
#print axioms SparseHalfSuite.PureBand00.rows020
#print axioms SparseHalfSuite.PureBand00.rows024
#print axioms SparseHalfSuite.PureBand00.rows028
