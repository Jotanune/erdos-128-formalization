import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch25

def z200 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask200 : StrictDeficit graph (active 200) z200 := by decide +kernel
def z201 : Fin 20→ℕ := ![1,4,3,0,4,0,4,1,4,3,4,0,0,4,3,1,4,4,3,1]
theorem mask201 : StrictFeasible graph (active 201) z201 := by decide +kernel
def z202 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask202 : StrictDeficit graph (active 202) z202 := by decide +kernel
def z203 : Fin 20→ℕ := ![0,0,1,1,0,0,1,0,1,1,1,0,0,0,0,0,1,1,1,0]
theorem mask203 : StrictDeficit graph (active 203) z203 := by decide +kernel
def z204 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,3,0,1,0,0,3,0,3,3,1,0,1]
theorem mask204 : StrictDeficit graph (active 204) z204 := by decide +kernel
def z205 : Fin 20→ℕ := ![0,1,1,0,1,0,1,0,1,1,1,0,0,1,1,0,1,1,1,0]
theorem mask205 : StrictDeficit graph (active 205) z205 := by decide +kernel
def z206 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask206 : StrictDeficit graph (active 206) z206 := by decide +kernel
def z207 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask207 : StrictDeficit graph (active 207) z207 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch25
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask200
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask201
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask202
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask203
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask204
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask205
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask206
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch25.mask207
