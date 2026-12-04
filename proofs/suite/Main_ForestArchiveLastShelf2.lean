import Main_ForestArchiveVectorBook
import Main_ForestVectorLast1_072_024
import Main_ForestVectorLast1_096_024
import Main_ForestVectorLast1_120_024
namespace SparseHalfSuite.Cuts.Archive.Historical.LastPairs2
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
private def b0 := vectorBook true SparseHalfSuite.VectorLast1_072_024.tape 24 SparseHalfSuite.VectorLast1_072_024.checked
private def b1 := vectorBook true SparseHalfSuite.VectorLast1_096_024.tape 24 SparseHalfSuite.VectorLast1_096_024.checked
private def b2 := vectorBook true SparseHalfSuite.VectorLast1_120_024.tape 24 SparseHalfSuite.VectorLast1_120_024.checked
def shelf : Array CertifiedBox :=
  pairInto ⟨(84127/204800),(5259/12800),(1/2),(129/256),(1/25),(2/47),(485/1024),(243/512)⟩ 0 (b0[23]?) (b1[0]?) ++
  pairInto ⟨(8411/20480),(84127/204800),(1/2),(129/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b1[2]?) (b1[3]?) ++
  pairInto ⟨(8411/20480),(84127/204800),(1/2),(129/256),(1/25),(2/47),(485/1024),(243/512)⟩ 0 (b1[4]?) (b1[5]?) ++
  pairInto ⟨(84093/204800),(8411/20480),(1/2),(129/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b1[6]?) (b1[7]?) ++
  pairInto ⟨(41953/102400),(83923/204800),(67/128),(17/32),(1/25),(2/47),(31/64),(125/256)⟩ 0 (b2[1]?) (b2[2]?) ++
  pairInto ⟨(10501/25600),(3361/8192),(31/64),(249/512),(1/25),(2/47),(241/512),(483/1024)⟩ 0 (b2[11]?) (b2[12]?) ++
  pairInto ⟨(20951/51200),(83821/204800),(35/64),(71/128),(1/25),(2/47),(31/64),(125/256)⟩ 0 (b2[19]?) (b2[20]?)
theorem exactPairs : shelf.size=7:=by native_decide
end SparseHalfSuite.Cuts.Archive.Historical.LastPairs2
#print axioms SparseHalfSuite.Cuts.Archive.Historical.LastPairs2.exactPairs
