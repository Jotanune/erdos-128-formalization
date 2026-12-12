import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch32 : walk accept 8 43561461176254429003428951455925534724096 = true := by decide +kernel

theorem branch33 : walk accept 8 43561461176888254265764134293716724617216 = true := by decide +kernel

theorem branch34 : walk accept 8 43561463773036683533168725186928034451456 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch32
#print axioms SparseHalfSuite.Graphon.Third.Census.branch33
#print axioms SparseHalfSuite.Graphon.Third.Census.branch34
