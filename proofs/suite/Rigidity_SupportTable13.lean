import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch13

def z104 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask104 : StrictDeficit graph (active 104) z104 := by decide +kernel
def z105 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask105 : StrictDeficit graph (active 105) z105 := by decide +kernel
def z106 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask106 : StrictDeficit graph (active 106) z106 := by decide +kernel
def z107 : Fin 20→ℕ := ![3,1,0,0,1,0,3,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask107 : StrictDeficit graph (active 107) z107 := by decide +kernel
def z108 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask108 : StrictDeficit graph (active 108) z108 := by decide +kernel
def z109 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask109 : StrictDeficit graph (active 109) z109 := by decide +kernel
def z110 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask110 : StrictDeficit graph (active 110) z110 := by decide +kernel
def z111 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask111 : StrictDeficit graph (active 111) z111 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask104
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask105
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask106
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask107
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask108
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask109
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask110
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch13.mask111
