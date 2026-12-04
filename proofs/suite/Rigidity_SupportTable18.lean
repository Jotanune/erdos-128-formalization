import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch18

def z144 : Fin 20→ℕ := ![3,1,0,0,4,0,0,1,3,0,0,0,0,4,0,4,3,1,0,0]
theorem mask144 : StrictDeficit graph (active 144) z144 := by decide +kernel
def z145 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask145 : StrictDeficit graph (active 145) z145 := by decide +kernel
def z146 : Fin 20→ℕ := ![4,2,0,13,2,0,15,15,2,0,15,2,0,2,0,2,4,15,11,4]
theorem mask146 : StrictFeasible graph (active 146) z146 := by decide +kernel
def z147 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask147 : StrictDeficit graph (active 147) z147 := by decide +kernel
def z148 : Fin 20→ℕ := ![1,0,0,0,1,0,0,0,1,0,0,0,0,1,0,1,1,0,0,0]
theorem mask148 : StrictDeficit graph (active 148) z148 := by decide +kernel
def z149 : Fin 20→ℕ := ![0,1,3,0,1,3,0,1,3,0,3,0,0,1,0,1,3,1,0,3]
theorem mask149 : StrictDeficit graph (active 149) z149 := by decide +kernel
def z150 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask150 : StrictDeficit graph (active 150) z150 := by decide +kernel
def z151 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask151 : StrictDeficit graph (active 151) z151 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch18
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask144
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask145
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask146
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask147
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask148
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask149
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask150
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch18.mask151
