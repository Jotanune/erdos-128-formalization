import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch14

def z112 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask112 : StrictDeficit graph (active 112) z112 := by decide +kernel
def z113 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask113 : StrictDeficit graph (active 113) z113 := by decide +kernel
def z114 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask114 : StrictDeficit graph (active 114) z114 := by decide +kernel
def z115 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask115 : StrictDeficit graph (active 115) z115 := by decide +kernel
def z116 : Fin 20→ℕ := ![1,1,0,0,2,1,0,1,0,0,1,1,1,1,1,1,1,1,0,1]
theorem mask116 : StrictDeficit graph (active 116) z116 := by decide +kernel
def z117 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask117 : StrictDeficit graph (active 117) z117 := by decide +kernel
def z118 : Fin 20→ℕ := ![1,0,0,1,1,1,0,1,0,0,1,1,1,0,0,1,1,1,0,1]
theorem mask118 : StrictDeficit graph (active 118) z118 := by decide +kernel
def z119 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask119 : StrictDeficit graph (active 119) z119 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch14
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask112
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask113
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask114
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask115
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask116
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask117
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask118
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch14.mask119
