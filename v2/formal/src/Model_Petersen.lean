import Finite_Half_Check
namespace SparseHalfSuite.FiniteCheck.Petersen
/-- The ten two-subsets of a five-set in lexicographic order, as bit masks. -/
def label (i : Fin 10) : Nat := [3,5,9,17,6,10,18,12,20,24][i.val]!
def adjacent (i j : Fin 10) : Bool := (label i &&& label j)==0
def witness (i : Fin 10) : Nat := [2,2,2,2,2,0,0,0,0,0][i.val]!
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem enumeration : check 10 2 2 16 adjacent = true := by decide
theorem properties : (∀ i j,adjacent i j=adjacent j i) ∧ (∀ i,adjacent i i=false) ∧
    (∀ i,witness i≤2) ∧ (∑ i,witness i)=10 ∧ bill adjacent witness=16 := by decide

theorem exact_half : beta (realMatrix adjacent) (Regular.uniform (Fin 10))=(1:ℝ)/50 := by
  obtain ⟨sy,di,cap,quota,cost⟩ := properties
  have lo := certified_lower adjacent sy di (Or.inr ⟨by decide,enumeration⟩)
  have hi := certified_upper adjacent witness cap quota
  rw [cost] at hi
  norm_num at lo hi ⊢
  linarith
end SparseHalfSuite.FiniteCheck.Petersen
#print axioms SparseHalfSuite.FiniteCheck.Petersen.enumeration
#print axioms SparseHalfSuite.FiniteCheck.Petersen.properties
#print axioms SparseHalfSuite.FiniteCheck.Petersen.exact_half
