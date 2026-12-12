import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch22

def z176 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask176 : StrictDeficit graph (active 176) z176 := by decide +kernel
def z177 : Fin 20→ℕ := ![1,3,0,0,1,0,3,3,1,0,3,0,0,1,0,1,1,3,0,3]
theorem mask177 : StrictDeficit graph (active 177) z177 := by decide +kernel
def z178 : Fin 20→ℕ := ![0,1,0,0,0,0,1,1,0,0,1,0,0,0,0,0,0,1,0,1]
theorem mask178 : StrictDeficit graph (active 178) z178 := by decide +kernel
def z179 : Fin 20→ℕ := ![1,0,0,3,1,0,3,3,1,0,3,0,0,1,0,1,1,3,3,0]
theorem mask179 : StrictDeficit graph (active 179) z179 := by decide +kernel
def z180 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask180 : StrictDeficit graph (active 180) z180 := by decide +kernel
def z181 : Fin 20→ℕ := ![0,1,0,0,1,0,0,1,0,0,0,0,0,1,0,1,0,1,0,0]
theorem mask181 : StrictDeficit graph (active 181) z181 := by decide +kernel
def z182 : Fin 20→ℕ := ![1,0,0,1,1,1,1,1,1,0,2,0,1,0,0,1,1,1,1,1]
theorem mask182 : StrictDeficit graph (active 182) z182 := by decide +kernel
def z183 : Fin 20→ℕ := ![1,0,1,1,1,1,0,1,1,0,1,1,0,1,0,1,2,1,0,1]
theorem mask183 : StrictDeficit graph (active 183) z183 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch22
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask176
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask177
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask178
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask179
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask180
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask181
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask182
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch22.mask183
