import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch17

def z136 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask136 : StrictDeficit graph (active 136) z136 := by decide +kernel
def z137 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask137 : StrictDeficit graph (active 137) z137 := by decide +kernel
def z138 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask138 : StrictDeficit graph (active 138) z138 := by decide +kernel
def z139 : Fin 20→ℕ := ![4,3,0,1,4,0,4,4,4,0,4,0,0,4,0,4,4,4,1,3]
theorem mask139 : StrictDeficit graph (active 139) z139 := by decide +kernel
def z140 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask140 : StrictDeficit graph (active 140) z140 := by decide +kernel
def z141 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask141 : StrictDeficit graph (active 141) z141 := by decide +kernel
def z142 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask142 : StrictDeficit graph (active 142) z142 := by decide +kernel
def z143 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask143 : StrictDeficit graph (active 143) z143 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch17
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask136
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask137
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask138
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask139
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask140
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask141
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask142
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch17.mask143
