import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch16 : walk accept 8 1299024991316744112863184861270016 = true := by decide +kernel

theorem branch17 : walk accept 8 1299025146059239800163682368884736 = true := by decide +kernel

theorem branch18 : walk accept 8 3895173420546378995265475864170496 = true := by decide +kernel

theorem branch19 : walk accept 8 3895173420584148703756396171104256 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch16
#print axioms SparseHalfSuite.Graphon.Third.Census.branch17
#print axioms SparseHalfSuite.Graphon.Third.Census.branch18
#print axioms SparseHalfSuite.Graphon.Third.Census.branch19
