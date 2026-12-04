import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch07

def z56 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask56 : StrictDeficit graph (active 56) z56 := by decide +kernel
def z57 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask57 : StrictDeficit graph (active 57) z57 := by decide +kernel
def z58 : Fin 20→ℕ := ![4,4,0,0,4,0,4,3,4,1,4,0,1,3,0,4,4,4,0,4]
theorem mask58 : StrictDeficit graph (active 58) z58 := by decide +kernel
def z59 : Fin 20→ℕ := ![9,9,0,4,9,0,9,9,5,4,9,4,4,5,0,9,9,13,0,9]
theorem mask59 : StrictDeficit graph (active 59) z59 := by decide +kernel
def z60 : Fin 20→ℕ := ![1,3,0,0,3,0,1,3,1,0,1,0,0,3,0,3,1,3,0,1]
theorem mask60 : StrictDeficit graph (active 60) z60 := by decide +kernel
def z61 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask61 : StrictDeficit graph (active 61) z61 := by decide +kernel
def z62 : Fin 20→ℕ := ![1,3,0,0,3,0,1,1,1,2,1,0,2,1,0,3,1,3,0,1]
theorem mask62 : StrictDeficit graph (active 62) z62 := by decide +kernel
def z63 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask63 : StrictDeficit graph (active 63) z63 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch07
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask56
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask57
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask58
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask59
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask60
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask61
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask62
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch07.mask63
