import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch20 : walk accept 8 10635122357445343613228618918752423936 = true := by decide +kernel

theorem branch21 : walk accept 8 10635122357600086108915919416260038656 = true := by decide +kernel

theorem branch22 : walk accept 8 10635122991270605948411456709942317056 = true := by decide +kernel

theorem branch23 : walk accept 8 10635122991270643718119947630249250816 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch20
#print axioms SparseHalfSuite.Graphon.Third.Census.branch21
#print axioms SparseHalfSuite.Graphon.Third.Census.branch22
#print axioms SparseHalfSuite.Graphon.Third.Census.branch23
