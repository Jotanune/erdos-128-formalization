import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch03

def z24 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask24 : StrictDeficit graph (active 24) z24 := by decide +kernel
def z25 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask25 : StrictDeficit graph (active 25) z25 := by decide +kernel
def z26 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask26 : StrictDeficit graph (active 26) z26 := by decide +kernel
def z27 : Fin 20→ℕ := ![1,1,4,4,1,0,1,1,1,4,1,4,0,1,0,1,5,5,0,1]
theorem mask27 : StrictFeasible graph (active 27) z27 := by decide +kernel
def z28 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask28 : StrictDeficit graph (active 28) z28 := by decide +kernel
def z29 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask29 : StrictDeficit graph (active 29) z29 := by decide +kernel
def z30 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask30 : StrictDeficit graph (active 30) z30 := by decide +kernel
def z31 : Fin 20→ℕ := ![0,0,1,1,0,0,0,0,0,1,0,1,0,0,0,0,1,1,0,0]
theorem mask31 : StrictDeficit graph (active 31) z31 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch03
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask24
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask25
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask26
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask27
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask28
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask29
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask30
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch03.mask31
