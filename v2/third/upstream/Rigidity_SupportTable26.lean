import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch26

def z208 : Fin 20→ℕ := ![15,2,0,0,15,0,4,2,13,0,4,2,0,15,4,11,15,2,2,2]
theorem mask208 : StrictFeasible graph (active 208) z208 := by decide +kernel
def z209 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask209 : StrictDeficit graph (active 209) z209 := by decide +kernel
def z210 : Fin 20→ℕ := ![2,5,0,1,2,0,6,6,1,0,6,1,0,2,1,1,2,6,1,5]
theorem mask210 : StrictFeasible graph (active 210) z210 := by decide +kernel
def z211 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask211 : StrictDeficit graph (active 211) z211 := by decide +kernel
def z212 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask212 : StrictDeficit graph (active 212) z212 := by decide +kernel
def z213 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask213 : StrictDeficit graph (active 213) z213 := by decide +kernel
def z214 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,0,0,3,1,0,1,1,0,1,3,3,0]
theorem mask214 : StrictDeficit graph (active 214) z214 := by decide +kernel
def z215 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask215 : StrictDeficit graph (active 215) z215 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch26
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask208
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask209
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask210
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask211
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask212
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask213
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask214
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch26.mask215
