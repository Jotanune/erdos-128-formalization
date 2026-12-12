import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem branch28 : walk accept 8 5318210374460422621912377193566048256 = true := by decide +kernel

theorem branch29 : walk accept 8 5318211008130980231116405407555260416 = true := by decide +kernel

theorem branch30 : walk accept 8 5320807156560209865998807698558160896 = true := by decide +kernel

theorem branch31 : walk accept 8 15954631122839536840005892143946141696 = true := by decide +kernel
end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.branch28
#print axioms SparseHalfSuite.Graphon.Third.Census.branch29
#print axioms SparseHalfSuite.Graphon.Third.Census.branch30
#print axioms SparseHalfSuite.Graphon.Third.Census.branch31
