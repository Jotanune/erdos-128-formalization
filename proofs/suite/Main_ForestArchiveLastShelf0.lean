import Main_ForestArchiveVectorBook
import Main_ForestVectorLast1_000_024
import Main_ForestVectorLast1_024_024
namespace SparseHalfSuite.Cuts.Archive.Historical.LastPairs0
open SparseHalfSuite.Cuts SparseHalfSuite.Forest
private def b0 := vectorBook true SparseHalfSuite.VectorLast1_000_024.tape 24 SparseHalfSuite.VectorLast1_000_024.checked
private def b1 := vectorBook true SparseHalfSuite.VectorLast1_024_024.tape 24 SparseHalfSuite.VectorLast1_024_024.checked
def shelf : Array CertifiedBox :=
  pairInto ⟨(21257/51200),(17009/40960),(1/2),(65/128),(1/25),(2/47),(123/256),(31/64)⟩ 0 (b0[6]?) (b0[7]?) ++
  pairInto ⟨(84467/204800),(21121/51200),(1/2),(65/128),(1/25),(2/47),(245/512),(123/256)⟩ 0 (b0[22]?) (b0[23]?) ++
  pairInto ⟨(84637/204800),(42327/102400),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩ 0 (b1[5]?) (b1[6]?) ++
  pairInto ⟨(4231/10240),(84637/204800),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩ 0 (b1[10]?) (b1[11]?) ++
  pairInto ⟨(84603/204800),(4231/10240),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩ 0 (b1[12]?) (b1[13]?) ++
  pairInto ⟨(42293/102400),(84603/204800),(63/128),(127/256),(1/25),(2/47),(243/512),(487/1024)⟩ 0 (b1[15]?) (b1[16]?) ++
  pairInto ⟨(42293/102400),(84603/204800),(243/512),(61/128),(1/25),(2/47),(483/1024),(121/256)⟩ 0 (b1[17]?) (b1[18]?)
theorem exactPairs : shelf.size=7:=by native_decide
end SparseHalfSuite.Cuts.Archive.Historical.LastPairs0
#print axioms SparseHalfSuite.Cuts.Archive.Historical.LastPairs0.exactPairs
