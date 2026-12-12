import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch11

def z88 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask88 : StrictDeficit graph (active 88) z88 := by decide +kernel
def z89 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask89 : StrictDeficit graph (active 89) z89 := by decide +kernel
def z90 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask90 : StrictDeficit graph (active 90) z90 := by decide +kernel
def z91 : Fin 20→ℕ := ![0,0,1,1,0,0,0,0,0,1,0,1,0,0,0,0,1,1,0,0]
theorem mask91 : StrictDeficit graph (active 91) z91 := by decide +kernel
def z92 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask92 : StrictDeficit graph (active 92) z92 := by decide +kernel
def z93 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask93 : StrictDeficit graph (active 93) z93 := by decide +kernel
def z94 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask94 : StrictDeficit graph (active 94) z94 := by decide +kernel
def z95 : Fin 20→ℕ := ![0,0,1,1,0,0,0,0,0,1,0,1,0,0,0,0,1,1,0,0]
theorem mask95 : StrictDeficit graph (active 95) z95 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch11
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask88
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask89
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask90
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask91
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask92
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask93
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask94
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch11.mask95
