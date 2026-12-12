import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch23

def z184 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask184 : StrictDeficit graph (active 184) z184 := by decide +kernel
def z185 : Fin 20→ℕ := ![1,3,0,0,3,0,1,3,1,0,1,0,0,3,0,3,1,3,0,1]
theorem mask185 : StrictDeficit graph (active 185) z185 := by decide +kernel
def z186 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask186 : StrictDeficit graph (active 186) z186 := by decide +kernel
def z187 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask187 : StrictDeficit graph (active 187) z187 := by decide +kernel
def z188 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask188 : StrictDeficit graph (active 188) z188 := by decide +kernel
def z189 : Fin 20→ℕ := ![0,1,3,0,1,3,0,0,3,1,3,0,1,0,0,1,3,1,0,3]
theorem mask189 : StrictDeficit graph (active 189) z189 := by decide +kernel
def z190 : Fin 20→ℕ := ![1,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,1,1,1,0]
theorem mask190 : StrictDeficit graph (active 190) z190 := by decide +kernel
def z191 : Fin 20→ℕ := ![0,0,1,1,0,0,0,0,0,1,0,1,0,0,0,0,1,1,0,0]
theorem mask191 : StrictDeficit graph (active 191) z191 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch23
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask184
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask185
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask186
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask187
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask188
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask189
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask190
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch23.mask191
