import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch15

def z120 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask120 : StrictDeficit graph (active 120) z120 := by decide +kernel
def z121 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask121 : StrictDeficit graph (active 121) z121 := by decide +kernel
def z122 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,0,0]
theorem mask122 : StrictDeficit graph (active 122) z122 := by decide +kernel
def z123 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask123 : StrictDeficit graph (active 123) z123 := by decide +kernel
def z124 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask124 : StrictDeficit graph (active 124) z124 := by decide +kernel
def z125 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask125 : StrictDeficit graph (active 125) z125 := by decide +kernel
def z126 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask126 : StrictDeficit graph (active 126) z126 := by decide +kernel
def z127 : Fin 20→ℕ := ![0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0]
theorem mask127 : StrictDeficit graph (active 127) z127 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch15
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask120
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask121
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask122
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask123
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask124
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask125
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask126
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch15.mask127
