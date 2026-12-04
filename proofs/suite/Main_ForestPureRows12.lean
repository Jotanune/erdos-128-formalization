import Main_ForestPureTable
namespace SparseHalfSuite.ForestPureRows12
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows384 : List OuterRecord := [
  ⟨(65/192), (11/32), 0, 1, (1/25), (2/47), 0, 1⟩]
theorem rows384_exclude : rows384.all (fun b=>b.pureTest (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestPureRows12
#print axioms SparseHalfSuite.ForestPureRows12.rows384_exclude
