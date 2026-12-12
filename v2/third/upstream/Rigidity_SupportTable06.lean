import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch06

def z48 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask48 : StrictDeficit graph (active 48) z48 := by decide +kernel
def z49 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask49 : StrictDeficit graph (active 49) z49 := by decide +kernel
def z50 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask50 : StrictDeficit graph (active 50) z50 := by decide +kernel
def z51 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask51 : StrictDeficit graph (active 51) z51 := by decide +kernel
def z52 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask52 : StrictDeficit graph (active 52) z52 := by decide +kernel
def z53 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask53 : StrictDeficit graph (active 53) z53 := by decide +kernel
def z54 : Fin 20→ℕ := ![4,3,0,1,4,1,3,4,3,0,4,1,1,3,0,4,4,4,0,4]
theorem mask54 : StrictFeasible graph (active 54) z54 := by decide +kernel
def z55 : Fin 20→ℕ := ![4,3,0,1,4,1,3,4,3,0,4,1,1,3,0,4,4,4,0,4]
theorem mask55 : StrictDeficit graph (active 55) z55 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch06
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask48
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask49
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask50
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask51
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask52
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask53
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask54
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch06.mask55
