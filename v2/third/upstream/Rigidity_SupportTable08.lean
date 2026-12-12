import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch08

def z64 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask64 : StrictDeficit graph (active 64) z64 := by decide +kernel
def z65 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask65 : StrictDeficit graph (active 65) z65 := by decide +kernel
def z66 : Fin 20→ℕ := ![1,3,0,0,0,0,4,3,1,0,4,0,0,0,0,0,1,3,0,4]
theorem mask66 : StrictDeficit graph (active 66) z66 := by decide +kernel
def z67 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask67 : StrictDeficit graph (active 67) z67 := by decide +kernel
def z68 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask68 : StrictDeficit graph (active 68) z68 := by decide +kernel
def z69 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask69 : StrictDeficit graph (active 69) z69 := by decide +kernel
def z70 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask70 : StrictDeficit graph (active 70) z70 := by decide +kernel
def z71 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask71 : StrictDeficit graph (active 71) z71 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch08
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask64
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask65
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask66
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask67
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask68
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask69
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask70
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch08.mask71
