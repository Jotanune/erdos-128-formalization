import Main_ForestOuterTable
namespace SparseHalfSuite.ForestOuterRows06
open SparseHalfSuite.Cuts
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def rows192 : List OuterRecord := [
  ⟨(2553/6400), (257/640), 0, 1, (1/25), (2/47), (1/2), 1⟩,
  ⟨(41103/102400), (257/640), (21/32), (11/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(82189/204800), (41103/102400), (21/32), (11/16), (1/25), (2/47), (63/128), 1⟩,
  ⟨(20407/51200), (2553/6400), 0, 1, (1/25), (2/47), (1/2), 1⟩]
theorem rows192_exclude : rows192.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

def rows196 : List OuterRecord := [
  ⟨(317/800), (257/640), (1/2), 1, (1/25), (2/47), (1/2), 1⟩,
  ⟨(1/3), (65/192), 0, 1, (1/25), (2/47), 0, 1⟩]
theorem rows196_exclude : rows196.all (fun b=>b.excludes (49/2000))=true := by decide +kernel

end SparseHalfSuite.ForestOuterRows06
#print axioms SparseHalfSuite.ForestOuterRows06.rows192_exclude
#print axioms SparseHalfSuite.ForestOuterRows06.rows196_exclude
