import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch24

def z192 : Fin 20→ℕ := ![2,11,0,0,4,0,11,11,2,0,11,0,0,4,2,2,2,11,2,9]
theorem mask192 : StrictFeasible graph (active 192) z192 := by decide +kernel
def z193 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask193 : StrictDeficit graph (active 193) z193 := by decide +kernel
def z194 : Fin 20→ℕ := ![2,13,0,2,4,0,15,15,2,0,15,0,0,4,2,2,2,15,4,11]
theorem mask194 : StrictFeasible graph (active 194) z194 := by decide +kernel
def z195 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask195 : StrictDeficit graph (active 195) z195 := by decide +kernel
def z196 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask196 : StrictDeficit graph (active 196) z196 := by decide +kernel
def z197 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask197 : StrictDeficit graph (active 197) z197 := by decide +kernel
def z198 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask198 : StrictDeficit graph (active 198) z198 := by decide +kernel
def z199 : Fin 20→ℕ := ![1,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,1,1,1,0]
theorem mask199 : StrictDeficit graph (active 199) z199 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch24
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask192
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask193
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask194
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask195
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask196
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask197
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask198
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch24.mask199
