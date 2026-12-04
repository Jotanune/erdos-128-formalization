import Main_ForestPureRows04
import Main_ForestPureThreshold
open SparseHalfSuite.Cuts
namespace SparseHalfSuite.PureBand04
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem rows128 : SparseHalfSuite.ForestPureRows04.rows128.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows132 : SparseHalfSuite.ForestPureRows04.rows132.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows136 : SparseHalfSuite.ForestPureRows04.rows136.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows140 : SparseHalfSuite.ForestPureRows04.rows140.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows144 : SparseHalfSuite.ForestPureRows04.rows144.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows148 : SparseHalfSuite.ForestPureRows04.rows148.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows152 : SparseHalfSuite.ForestPureRows04.rows152.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
theorem rows156 : SparseHalfSuite.ForestPureRows04.rows156.all (fun b : OuterRecord=>b.pureBand bandBottom bandTop)=true := by decide +kernel
end SparseHalfSuite.PureBand04
#print axioms SparseHalfSuite.PureBand04.rows128
#print axioms SparseHalfSuite.PureBand04.rows132
#print axioms SparseHalfSuite.PureBand04.rows136
#print axioms SparseHalfSuite.PureBand04.rows140
#print axioms SparseHalfSuite.PureBand04.rows144
#print axioms SparseHalfSuite.PureBand04.rows148
#print axioms SparseHalfSuite.PureBand04.rows152
#print axioms SparseHalfSuite.PureBand04.rows156
