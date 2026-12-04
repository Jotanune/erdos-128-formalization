import Main_ForestPureRows01
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand01
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows032 : SparseHalfSuite.ForestPureRows01.rows032.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows036 : SparseHalfSuite.ForestPureRows01.rows036.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows040 : SparseHalfSuite.ForestPureRows01.rows040.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows044 : SparseHalfSuite.ForestPureRows01.rows044.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows048 : SparseHalfSuite.ForestPureRows01.rows048.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows052 : SparseHalfSuite.ForestPureRows01.rows052.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows056 : SparseHalfSuite.ForestPureRows01.rows056.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows060 : SparseHalfSuite.ForestPureRows01.rows060.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand01
#print axioms SparseHalfSuite.PureBand01.rows032
#print axioms SparseHalfSuite.PureBand01.rows036
#print axioms SparseHalfSuite.PureBand01.rows040
#print axioms SparseHalfSuite.PureBand01.rows044
#print axioms SparseHalfSuite.PureBand01.rows048
#print axioms SparseHalfSuite.PureBand01.rows052
#print axioms SparseHalfSuite.PureBand01.rows056
#print axioms SparseHalfSuite.PureBand01.rows060
