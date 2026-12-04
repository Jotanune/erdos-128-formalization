import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch21

def z168 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask168 : StrictDeficit graph (active 168) z168 := by decide +kernel
def z169 : Fin 20→ℕ := ![1,3,0,0,3,0,1,3,1,0,1,0,0,3,0,3,1,3,0,1]
theorem mask169 : StrictDeficit graph (active 169) z169 := by decide +kernel
def z170 : Fin 20→ℕ := ![4,4,0,0,4,0,4,3,4,1,4,0,1,3,0,4,4,4,0,4]
theorem mask170 : StrictDeficit graph (active 170) z170 := by decide +kernel
def z171 : Fin 20→ℕ := ![1,0,0,1,1,0,1,0,1,1,1,0,1,0,0,1,1,1,1,0]
theorem mask171 : StrictDeficit graph (active 171) z171 := by decide +kernel
def z172 : Fin 20→ℕ := ![1,3,0,0,3,0,1,0,1,3,1,0,3,0,0,3,1,3,0,1]
theorem mask172 : StrictDeficit graph (active 172) z172 := by decide +kernel
def z173 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask173 : StrictDeficit graph (active 173) z173 := by decide +kernel
def z174 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask174 : StrictDeficit graph (active 174) z174 := by decide +kernel
def z175 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask175 : StrictDeficit graph (active 175) z175 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch21
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask168
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask169
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask170
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask171
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask172
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask173
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask174
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch21.mask175
