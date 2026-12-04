import Inertia_Contacts
namespace SparseHalfSuite.Contacts.TwoStep
def block : Block := ⟨[18,37,10,20,41,82,32],[
  [1,1,-1,-1,1,0,-2],
  [1,1,1,-1,-1,0,0],
  [-1,1,1,1,-1,0,0],
  [-1,-1,1,1,1,0,0],
  [1,-1,-1,1,1,0,0],
  [0,0,0,0,0,0,2],
  [-2,0,0,0,0,2,0]]⟩
def masks : List Nat := [5,9,64,65,69,73,74,84]
def edges : List (Nat × Nat) := [(5,9),(5,74),(9,84),(64,74),(64,84),(69,73),(69,74),(73,84)]
set_option maxRecDepth 8192 in
theorem inverse_exact : squareInverse block = true := by decide
set_option maxRecDepth 8192 in
theorem masks_exact : newMasks block = masks := by decide
set_option maxRecDepth 8192 in
theorem pairs_exact : pairs block masks = edges := by decide
theorem clique_order : maxClique edges masks = 2 := by decide
theorem new_type_bound {c : List Nat} (sub : c.Sublist (newMasks block))
    (ok : c.Pairwise fun i j=>(i,j)∈pairs block (newMasks block)) : c.length ≤ 2 := by
  rw [masks_exact] at sub ok
  rw [pairs_exact] at ok
  rw [←clique_order]
  exact size_bound sub ok
end SparseHalfSuite.Contacts.TwoStep
#print axioms SparseHalfSuite.Contacts.TwoStep.inverse_exact
#print axioms SparseHalfSuite.Contacts.TwoStep.masks_exact
#print axioms SparseHalfSuite.Contacts.TwoStep.pairs_exact
#print axioms SparseHalfSuite.Contacts.TwoStep.clique_order
#print axioms SparseHalfSuite.Contacts.TwoStep.new_type_bound
