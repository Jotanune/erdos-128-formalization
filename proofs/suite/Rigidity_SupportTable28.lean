import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch28

def z224 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask224 : StrictDeficit graph (active 224) z224 := by decide +kernel
def z225 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask225 : StrictDeficit graph (active 225) z225 := by decide +kernel
def z226 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask226 : StrictDeficit graph (active 226) z226 := by decide +kernel
def z227 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask227 : StrictDeficit graph (active 227) z227 := by decide +kernel
def z228 : Fin 20→ℕ := ![1,1,0,0,5,4,1,1,1,0,5,0,4,1,4,1,1,1,4,1]
theorem mask228 : StrictFeasible graph (active 228) z228 := by decide +kernel
def z229 : Fin 20→ℕ := ![3,4,1,0,4,1,3,4,4,0,4,0,0,4,0,4,4,4,0,4]
theorem mask229 : StrictDeficit graph (active 229) z229 := by decide +kernel
def z230 : Fin 20→ℕ := ![4,3,0,1,4,0,4,4,4,0,4,0,0,4,0,4,4,4,1,3]
theorem mask230 : StrictDeficit graph (active 230) z230 := by decide +kernel
def z231 : Fin 20→ℕ := ![1,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,1,1,1,0]
theorem mask231 : StrictDeficit graph (active 231) z231 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch28
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask224
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask225
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask226
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask227
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask228
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask229
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask230
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch28.mask231
