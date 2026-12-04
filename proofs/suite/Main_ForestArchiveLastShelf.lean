import Main_ForestArchiveLastShelf0
import Main_ForestArchiveLastShelf1
import Main_ForestArchiveLastShelf2
import Main_ForestArchiveLastShelf3
namespace SparseHalfSuite.Cuts.Archive.Historical.LastPairs
def shelf : Array CertifiedBox := SparseHalfSuite.Cuts.Archive.Historical.LastPairs0.shelf ++ SparseHalfSuite.Cuts.Archive.Historical.LastPairs1.shelf ++ SparseHalfSuite.Cuts.Archive.Historical.LastPairs2.shelf ++ SparseHalfSuite.Cuts.Archive.Historical.LastPairs3.shelf
theorem exactPairs : shelf.size=28:=by
  simp only [shelf,Array.size_append,SparseHalfSuite.Cuts.Archive.Historical.LastPairs0.exactPairs,SparseHalfSuite.Cuts.Archive.Historical.LastPairs1.exactPairs,SparseHalfSuite.Cuts.Archive.Historical.LastPairs2.exactPairs,SparseHalfSuite.Cuts.Archive.Historical.LastPairs3.exactPairs]
end SparseHalfSuite.Cuts.Archive.Historical.LastPairs
#print axioms SparseHalfSuite.Cuts.Archive.Historical.LastPairs.exactPairs
