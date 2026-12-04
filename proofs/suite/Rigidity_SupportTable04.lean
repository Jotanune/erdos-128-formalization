import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch04

def z32 : Fin 20→ℕ := ![3,1,0,0,0,0,4,1,3,0,4,0,0,0,0,0,3,1,0,4]
theorem mask32 : StrictDeficit graph (active 32) z32 := by decide +kernel
def z33 : Fin 20→ℕ := ![0,4,0,0,3,0,1,4,0,0,1,0,0,3,0,3,0,4,0,1]
theorem mask33 : StrictDeficit graph (active 33) z33 := by decide +kernel
def z34 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask34 : StrictDeficit graph (active 34) z34 := by decide +kernel
def z35 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask35 : StrictDeficit graph (active 35) z35 := by decide +kernel
def z36 : Fin 20→ℕ := ![11,2,0,0,4,2,9,2,11,0,11,0,2,2,0,4,11,2,0,11]
theorem mask36 : StrictFeasible graph (active 36) z36 := by decide +kernel
def z37 : Fin 20→ℕ := ![13,2,2,0,4,4,11,2,15,0,15,0,2,2,0,4,15,2,0,15]
theorem mask37 : StrictFeasible graph (active 37) z37 := by decide +kernel
def z38 : Fin 20→ℕ := ![3,1,0,0,1,0,3,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask38 : StrictDeficit graph (active 38) z38 := by decide +kernel
def z39 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask39 : StrictDeficit graph (active 39) z39 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch04
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask32
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask33
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask34
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask35
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask36
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask37
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask38
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch04.mask39
