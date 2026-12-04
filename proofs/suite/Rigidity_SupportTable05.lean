import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch05

def z40 : Fin 20→ℕ := ![1,5,0,0,5,0,1,4,1,1,1,0,1,4,0,5,1,5,0,1]
theorem mask40 : StrictFeasible graph (active 40) z40 := by decide +kernel
def z41 : Fin 20→ℕ := ![2,15,2,0,15,0,2,2,4,13,2,0,11,4,0,15,4,15,0,2]
theorem mask41 : StrictFeasible graph (active 41) z41 := by decide +kernel
def z42 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask42 : StrictDeficit graph (active 42) z42 := by decide +kernel
def z43 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask43 : StrictDeficit graph (active 43) z43 := by decide +kernel
def z44 : Fin 20→ℕ := ![11,6,0,0,6,2,11,4,11,2,13,0,4,2,0,6,11,6,0,13]
theorem mask44 : StrictFeasible graph (active 44) z44 := by decide +kernel
def z45 : Fin 20→ℕ := ![1,2,5,0,2,5,1,1,6,1,6,0,1,1,0,2,6,2,0,6]
theorem mask45 : StrictFeasible graph (active 45) z45 := by decide +kernel
def z46 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask46 : StrictDeficit graph (active 46) z46 := by decide +kernel
def z47 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask47 : StrictDeficit graph (active 47) z47 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch05
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask40
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask41
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask42
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask43
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask44
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask45
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask46
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch05.mask47
