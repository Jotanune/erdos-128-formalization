import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch20

def z160 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask160 : StrictDeficit graph (active 160) z160 := by decide +kernel
def z161 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask161 : StrictDeficit graph (active 161) z161 := by decide +kernel
def z162 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask162 : StrictDeficit graph (active 162) z162 := by decide +kernel
def z163 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask163 : StrictDeficit graph (active 163) z163 := by decide +kernel
def z164 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask164 : StrictDeficit graph (active 164) z164 := by decide +kernel
def z165 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask165 : StrictDeficit graph (active 165) z165 := by decide +kernel
def z166 : Fin 20→ℕ := ![1,0,0,1,1,0,1,1,1,0,1,0,0,1,0,1,1,1,1,0]
theorem mask166 : StrictDeficit graph (active 166) z166 := by decide +kernel
def z167 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask167 : StrictDeficit graph (active 167) z167 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch20
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask160
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask161
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask162
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask163
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask164
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask165
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask166
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch20.mask167
