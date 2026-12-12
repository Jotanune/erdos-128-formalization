import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch12 : walk accept 8 10636420431814700926357120561761488896 = true := by decide +kernel

theorem branch13 : walk accept 8 10636421065485258535561148775750701056 = true := by decide +kernel

theorem branch14 : walk accept 8 43566779386311783281733396199293730164736 = true := by decide +kernel

theorem branch15 : walk accept 8 1298391320759134908834970872057856 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch12
#print axioms SparseHalfSuite.Graphon.Third.Census.branch13
#print axioms SparseHalfSuite.Graphon.Third.Census.branch14
#print axioms SparseHalfSuite.Graphon.Third.Census.branch15
