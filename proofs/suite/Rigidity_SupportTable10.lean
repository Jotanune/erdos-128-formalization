import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch10

def z80 : Fin 20→ℕ := ![5,1,0,0,5,0,1,1,4,0,1,1,0,5,1,4,5,1,0,1]
theorem mask80 : StrictFeasible graph (active 80) z80 := by decide +kernel
def z81 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask81 : StrictDeficit graph (active 81) z81 := by decide +kernel
def z82 : Fin 20→ℕ := ![15,2,0,2,15,0,2,4,11,0,2,4,0,15,2,13,15,4,0,2]
theorem mask82 : StrictFeasible graph (active 82) z82 := by decide +kernel
def z83 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask83 : StrictDeficit graph (active 83) z83 := by decide +kernel
def z84 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask84 : StrictDeficit graph (active 84) z84 := by decide +kernel
def z85 : Fin 20→ℕ := ![0,1,1,0,1,1,0,1,1,0,1,0,0,1,0,1,1,1,0,1]
theorem mask85 : StrictDeficit graph (active 85) z85 := by decide +kernel
def z86 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask86 : StrictDeficit graph (active 86) z86 := by decide +kernel
def z87 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask87 : StrictDeficit graph (active 87) z87 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch10
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask80
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask81
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask82
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask83
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask84
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask85
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask86
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch10.mask87
