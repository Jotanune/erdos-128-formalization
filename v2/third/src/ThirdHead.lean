import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem head_check : limited (fun q=>front.contains q) 8 12 0 = true := by decide +kernel

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.head_check
