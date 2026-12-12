import Finite_Half_Check
namespace SparseHalfSuite.FiniteCheck.Pentagon
def adjacent (i j : Fin 5) : Bool := ((i.val+1)%5==j.val) || ((j.val+1)%5==i.val)
def witness (i : Fin 5) : Nat := [2,0,2,0,1][i.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem enumeration : check 5 3 1 4 adjacent = true := by decide
theorem properties : (∀ i j,adjacent i j=adjacent j i) ∧ (∀ i,adjacent i i=false) ∧
    (∀ i,witness i≤2) ∧ (∑ i,witness i)=5 ∧ bill adjacent witness=4 := by decide

theorem exact_half : beta (realMatrix adjacent) (Regular.uniform (Fin 5))=(1:ℝ)/50 := by
  obtain ⟨sy,di,cap,quota,cost⟩ := properties
  have lo := certified_lower adjacent sy di (Or.inl enumeration)
  have hi := certified_upper adjacent witness cap quota
  rw [cost] at hi
  norm_num at lo hi ⊢
  linarith
end SparseHalfSuite.FiniteCheck.Pentagon
#print axioms SparseHalfSuite.FiniteCheck.Pentagon.enumeration
#print axioms SparseHalfSuite.FiniteCheck.Pentagon.properties
#print axioms SparseHalfSuite.FiniteCheck.Pentagon.exact_half
