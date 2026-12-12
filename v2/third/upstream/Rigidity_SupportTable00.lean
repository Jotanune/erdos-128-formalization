import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch00

def z0 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask0 : StrictFeasible graph (active 0) z0 := by decide +kernel
def z1 : Fin 20→ℕ := ![0,4,0,0,3,0,1,4,0,0,1,0,0,3,0,3,0,4,0,1]
theorem mask1 : StrictDeficit graph (active 1) z1 := by decide +kernel
def z2 : Fin 20→ℕ := ![4,0,0,0,3,0,1,0,4,0,1,0,0,3,0,3,4,0,0,1]
theorem mask2 : StrictDeficit graph (active 2) z2 := by decide +kernel
def z3 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask3 : StrictDeficit graph (active 3) z3 := by decide +kernel
def z4 : Fin 20→ℕ := ![1,3,0,0,4,0,0,3,1,0,0,0,0,4,0,4,1,3,0,0]
theorem mask4 : StrictDeficit graph (active 4) z4 := by decide +kernel
def z5 : Fin 20→ℕ := ![1,1,4,0,1,4,1,1,5,0,5,0,0,1,0,1,5,1,0,5]
theorem mask5 : StrictFeasible graph (active 5) z5 := by decide +kernel
def z6 : Fin 20→ℕ := ![1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask6 : StrictDeficit graph (active 6) z6 := by decide +kernel
def z7 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask7 : StrictDeficit graph (active 7) z7 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch00
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask0
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask1
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask2
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask3
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask4
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask5
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask6
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch00.mask7
