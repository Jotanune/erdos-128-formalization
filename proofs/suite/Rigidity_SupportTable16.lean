import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch16

def z128 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask128 : StrictDeficit graph (active 128) z128 := by decide +kernel
def z129 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask129 : StrictDeficit graph (active 129) z129 := by decide +kernel
def z130 : Fin 20→ℕ := ![1,1,0,4,1,0,5,5,1,0,5,0,0,1,0,1,1,5,4,1]
theorem mask130 : StrictFeasible graph (active 130) z130 := by decide +kernel
def z131 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask131 : StrictDeficit graph (active 131) z131 := by decide +kernel
def z132 : Fin 20→ℕ := ![1,3,0,0,3,0,1,3,1,0,1,0,0,3,0,3,1,3,0,1]
theorem mask132 : StrictDeficit graph (active 132) z132 := by decide +kernel
def z133 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask133 : StrictDeficit graph (active 133) z133 := by decide +kernel
def z134 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask134 : StrictDeficit graph (active 134) z134 := by decide +kernel
def z135 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask135 : StrictDeficit graph (active 135) z135 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch16
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask128
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask129
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask130
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask131
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask132
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask133
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask134
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch16.mask135
