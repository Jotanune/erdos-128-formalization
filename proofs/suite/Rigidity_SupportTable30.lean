import Rigidity_SupportFrame
open Finset
namespace SparseHalfSuite.ChvatalModel.Supports.Batch30

def z240 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask240 : StrictDeficit graph (active 240) z240 := by decide +kernel
def z241 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask241 : StrictDeficit graph (active 241) z241 := by decide +kernel
def z242 : Fin 20→ℕ := ![3,1,0,0,3,0,1,1,0,0,1,3,0,3,3,0,3,1,0,1]
theorem mask242 : StrictDeficit graph (active 242) z242 := by decide +kernel
def z243 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask243 : StrictDeficit graph (active 243) z243 := by decide +kernel
def z244 : Fin 20→ℕ := ![0,0,0,0,1,1,0,0,0,0,1,0,1,0,1,0,0,0,1,0]
theorem mask244 : StrictDeficit graph (active 244) z244 := by decide +kernel
def z245 : Fin 20→ℕ := ![0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1]
theorem mask245 : StrictDeficit graph (active 245) z245 := by decide +kernel
def z246 : Fin 20→ℕ := ![0,0,0,0,1,1,0,0,0,0,1,0,1,0,1,0,0,0,1,0]
theorem mask246 : StrictDeficit graph (active 246) z246 := by decide +kernel
def z247 : Fin 20→ℕ := ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0]
theorem mask247 : StrictDeficit graph (active 247) z247 := by decide +kernel

end SparseHalfSuite.ChvatalModel.Supports.Batch30
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask240
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask241
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask242
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask243
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask244
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask245
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask246
#print axioms SparseHalfSuite.ChvatalModel.Supports.Batch30.mask247
