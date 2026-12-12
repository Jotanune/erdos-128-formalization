import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch08 : walk accept 8 2596465535373952350036116373508096 = true := by decide +kernel

theorem branch09 : walk accept 8 2597099205931561554064330362720256 = true := by decide +kernel

theorem branch10 : walk accept 8 2597099360674057241364827870334976 = true := by decide +kernel

theorem branch11 : walk accept 8 10636420431659958430669820064253874176 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch08
#print axioms SparseHalfSuite.Graphon.Third.Census.branch09
#print axioms SparseHalfSuite.Graphon.Third.Census.branch10
#print axioms SparseHalfSuite.Graphon.Third.Census.branch11
