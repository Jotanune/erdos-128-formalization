import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch12

def z96 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask96 : StrictDeficit graph (active 96) z96 := by decide +kernel
def z97 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask97 : StrictDeficit graph (active 97) z97 := by decide +kernel
def z98 : Fin 20→ℕ := ![3,1,0,0,1,0,3,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask98 : StrictDeficit graph (active 98) z98 := by decide +kernel
def z99 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask99 : StrictDeficit graph (active 99) z99 := by decide +kernel
def z100 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask100 : StrictDeficit graph (active 100) z100 := by decide +kernel
def z101 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask101 : StrictDeficit graph (active 101) z101 := by decide +kernel
def z102 : Fin 20→ℕ := ![3,1,0,0,1,0,3,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask102 : StrictDeficit graph (active 102) z102 := by decide +kernel
def z103 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask103 : StrictDeficit graph (active 103) z103 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch12
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask96
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask97
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask98
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask99
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask100
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask101
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask102
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch12.mask103
