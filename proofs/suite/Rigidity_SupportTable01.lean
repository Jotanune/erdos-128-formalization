import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch01

def z8 : Fin 20→ℕ := ![1,3,0,0,4,0,0,3,1,0,0,0,0,4,0,4,1,3,0,0]
theorem mask8 : StrictDeficit graph (active 8) z8 := by decide +kernel
def z9 : Fin 20→ℕ := ![2,11,2,0,11,0,2,9,4,2,2,0,0,11,0,11,4,11,0,2]
theorem mask9 : StrictFeasible graph (active 9) z9 := by decide +kernel
def z10 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask10 : StrictDeficit graph (active 10) z10 := by decide +kernel
def z11 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask11 : StrictDeficit graph (active 11) z11 := by decide +kernel
def z12 : Fin 20→ℕ := ![1,3,0,0,4,0,0,3,1,0,0,0,0,4,0,4,1,3,0,0]
theorem mask12 : StrictDeficit graph (active 12) z12 := by decide +kernel
def z13 : Fin 20→ℕ := ![11,4,4,0,2,2,13,2,15,2,15,0,0,2,0,2,15,4,0,15]
theorem mask13 : StrictFeasible graph (active 13) z13 := by decide +kernel
def z14 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask14 : StrictDeficit graph (active 14) z14 := by decide +kernel
def z15 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask15 : StrictDeficit graph (active 15) z15 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch01
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask8
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask9
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask10
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask11
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask12
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask13
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask14
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch01.mask15
