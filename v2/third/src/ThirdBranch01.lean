import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch04 : walk accept 8 317106144317467633825370607616 = true := by decide +kernel

theorem branch05 : walk accept 8 950776701926671662039359819776 = true := by decide +kernel

theorem branch06 : walk accept 8 950931406652650471616560500736 = true := by decide +kernel

theorem branch07 : walk accept 8 2596465380669226371226539172827136 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch04
#print axioms SparseHalfSuite.Graphon.Third.Census.branch05
#print axioms SparseHalfSuite.Graphon.Third.Census.branch06
#print axioms SparseHalfSuite.Graphon.Third.Census.branch07
