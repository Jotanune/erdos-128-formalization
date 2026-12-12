import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch00 : walk accept 8 270865512865619718376001536 = true := by decide +kernel

theorem branch01 : walk accept 8 633941423122069647932365213696 = true := by decide +kernel

theorem branch02 : walk accept 8 2596782370652756952050223368114176 = true := by decide +kernel

theorem branch03 : walk accept 8 10636420748649979730959134668756094976 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch00
#print axioms SparseHalfSuite.Graphon.Third.Census.branch01
#print axioms SparseHalfSuite.Graphon.Third.Census.branch02
#print axioms SparseHalfSuite.Graphon.Third.Census.branch03
