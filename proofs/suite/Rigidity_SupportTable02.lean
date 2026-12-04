import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch02

def z16 : Fin 20→ℕ := ![3,1,0,0,4,0,0,1,3,0,0,0,0,4,0,4,3,1,0,0]
theorem mask16 : StrictDeficit graph (active 16) z16 := by decide +kernel
def z17 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask17 : StrictDeficit graph (active 17) z17 := by decide +kernel
def z18 : Fin 20→ℕ := ![11,2,0,2,11,0,2,4,9,0,2,2,0,11,0,11,11,4,0,2]
theorem mask18 : StrictFeasible graph (active 18) z18 := by decide +kernel
def z19 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask19 : StrictDeficit graph (active 19) z19 := by decide +kernel
def z20 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask20 : StrictDeficit graph (active 20) z20 := by decide +kernel
def z21 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask21 : StrictDeficit graph (active 21) z21 := by decide +kernel
def z22 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask22 : StrictDeficit graph (active 22) z22 := by decide +kernel
def z23 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask23 : StrictDeficit graph (active 23) z23 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch02
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask16
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask17
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask18
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask19
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask20
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask21
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask22
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch02.mask23
