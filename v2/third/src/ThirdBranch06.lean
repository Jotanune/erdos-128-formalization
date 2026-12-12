import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch24 : walk accept 8 10637719139699873353002349921252151296 = true := by decide +kernel

theorem branch25 : walk accept 8 43566778088237568629146246507227921780736 = true := by decide +kernel

theorem branch26 : walk accept 8 43566778088237568666915954998148228714496 = true := by decide +kernel

theorem branch27 : walk accept 8 43566778088871393929251137835939418607616 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch24
#print axioms SparseHalfSuite.Graphon.Third.Census.branch25
#print axioms SparseHalfSuite.Graphon.Third.Census.branch26
#print axioms SparseHalfSuite.Graphon.Third.Census.branch27
