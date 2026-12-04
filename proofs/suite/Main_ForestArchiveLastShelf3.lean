import Main_ForestArchiveVectorBook
import Main_ForestVectorLast1_144_024
import Main_ForestVectorLast1_168_024
import Main_ForestVectorLast1_192_024
import Main_ForestVectorLast1_216_017
namespace SparseHalfSuite.Cuts.Archive.Historical.LastPairs3
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
private def b0 := vectorBook true SparseHalfSuite.VectorLast1_144_024.tape 24 SparseHalfSuite.VectorLast1_144_024.checked
private def b1 := vectorBook true SparseHalfSuite.VectorLast1_168_024.tape 24 SparseHalfSuite.VectorLast1_168_024.checked
private def b2 := vectorBook true SparseHalfSuite.VectorLast1_192_024.tape 24 SparseHalfSuite.VectorLast1_192_024.checked
private def b3 := vectorBook true SparseHalfSuite.VectorLast1_216_017.tape 17 SparseHalfSuite.VectorLast1_216_017.checked
def shelf : Array CertifiedBox :=
  pairInto ⟨(83719/204800),(10467/25600),(65/128),(131/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b0[5]?) (b0[6]?) ++
  pairInto ⟨(20849/51200),(83413/204800),(125/256),(63/128),(1/25),(2/47),(241/512),(483/1024)⟩ 0 (b1[9]?) (b1[10]?) ++
  pairInto ⟨(41681/102400),(83379/204800),(63/128),(1/2),(1/25),(2/47),(121/256),(243/512)⟩ 0 (b1[11]?) (b1[12]?) ++
  pairInto ⟨(41613/102400),(83243/204800),(133/256),(67/128),(1/25),(2/47),(61/128),(245/512)⟩ 0 (b2[7]?) (b2[8]?) ++
  pairInto ⟨(10399/25600),(83209/204800),(71/128),(9/16),(1/25),(2/47),(31/64),(125/256)⟩ 0 (b2[9]?) (b2[10]?) ++
  pairInto ⟨(82937/204800),(41477/102400),(67/128),(17/32),(1/25),(2/47),(61/128),(245/512)⟩ 0 (b2[22]?) (b2[23]?) ++
  pairInto ⟨(82291/204800),(20577/51200),(39/64),(79/128),(1/25),(2/47),(125/256),(63/128)⟩ 0 (b3[12]?) (b3[13]?)
theorem exactPairs : shelf.size=7:=by native_decide
end SparseHalfSuite.Cuts.Archive.Historical.LastPairs3
#print axioms SparseHalfSuite.Cuts.Archive.Historical.LastPairs3.exactPairs
