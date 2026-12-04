import Main_ForestArchiveVectorBook
import Main_ForestVectorLast1_024_024
import Main_ForestVectorLast1_048_024
import Main_ForestVectorLast1_072_024
namespace SparseHalfSuite.Cuts.Archive.Historical.LastPairs1
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
private def b0 := vectorBook true SparseHalfSuite.VectorLast1_024_024.tape 24 SparseHalfSuite.VectorLast1_024_024.checked
private def b1 := vectorBook true SparseHalfSuite.VectorLast1_048_024.tape 24 SparseHalfSuite.VectorLast1_048_024.checked
private def b2 := vectorBook true SparseHalfSuite.VectorLast1_072_024.tape 24 SparseHalfSuite.VectorLast1_072_024.checked
def shelf : Array CertifiedBox :=
  pairInto ⟨(42293/102400),(84603/204800),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩ 0 (b0[19]?) (b0[20]?) ++
  pairInto ⟨(84569/204800),(42293/102400),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩ 0 (b0[22]?) (b0[23]?) ++
  pairInto ⟨(10569/25600),(84569/204800),(63/128),(127/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b1[0]?) (b1[1]?) ++
  pairInto ⟨(16907/40960),(10569/25600),(63/128),(127/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b1[2]?) (b1[3]?) ++
  pairInto ⟨(84331/204800),(21087/51200),(127/256),(1/2),(1/25),(2/47),(485/1024),(243/512)⟩ 0 (b2[8]?) (b2[9]?) ++
  pairInto ⟨(42157/102400),(84331/204800),(127/256),(1/2),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b2[10]?) (b2[11]?) ++
  pairInto ⟨(84297/204800),(42157/102400),(127/256),(1/2),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b2[13]?) (b2[14]?)
theorem exactPairs : shelf.size=7:=by native_decide
end SparseHalfSuite.Cuts.Archive.Historical.LastPairs1
#print axioms SparseHalfSuite.Cuts.Archive.Historical.LastPairs1.exactPairs
