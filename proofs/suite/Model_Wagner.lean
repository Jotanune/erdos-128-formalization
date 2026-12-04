import Finite_Half_Check
namespace SparseHalfSuite.FiniteCheck.Wagner
def adjacent (i j : Fin 8) : Bool := ((i.val+1)%8==j.val) || ((j.val+1)%8==i.val) || ((i.val+4)%8==j.val)
def witness (i : Fin 8) : Nat := [2,0,2,0,0,2,0,2][i.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem enumeration : check 8 2 2 8 adjacent = true := by decide
theorem properties : (∀ i j,adjacent i j=adjacent j i) ∧ (∀ i,adjacent i i=false) ∧
    (∀ i,witness i≤2) ∧ (∑ i,witness i)=8 ∧ bill adjacent witness=8 := by decide

theorem exact_half : beta (realMatrix adjacent) (Regular.uniform (Fin 8))=(1:ℝ)/64 := by
  obtain ⟨sy,di,cap,quota,cost⟩ := properties
  have lo := certified_lower adjacent sy di (Or.inr ⟨by decide,enumeration⟩)
  have hi := certified_upper adjacent witness cap quota
  rw [cost] at hi
  norm_num at lo hi ⊢
  linarith
end SparseHalfSuite.FiniteCheck.Wagner
#print axioms SparseHalfSuite.FiniteCheck.Wagner.enumeration
#print axioms SparseHalfSuite.FiniteCheck.Wagner.properties
#print axioms SparseHalfSuite.FiniteCheck.Wagner.exact_half
