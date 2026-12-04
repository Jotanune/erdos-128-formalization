import Inertia_Contacts
namespace SparseHalfSuite.Contacts.Missing
def block : Block := ⟨[82,37,74,20,41,18,5],[
  [1,-1,-1,-1,1,0,2],
  [-1,1,1,-1,-1,2,0],
  [-1,1,1,1,-1,0,0],
  [-1,-1,1,1,1,0,0],
  [1,-1,-1,1,1,0,0],
  [0,2,0,0,0,0,-2],
  [2,0,0,0,0,-2,0]]⟩
def masks : List Nat := [9,10,32,64,96,104]
def edges : List (Nat × Nat) := [(9,32),(9,64),(9,96),(10,32),(10,64),(10,96)]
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
end SparseHalfSuite.Contacts.Missing
#print axioms SparseHalfSuite.Contacts.Missing.inverse_exact
#print axioms SparseHalfSuite.Contacts.Missing.masks_exact
#print axioms SparseHalfSuite.Contacts.Missing.pairs_exact
#print axioms SparseHalfSuite.Contacts.Missing.clique_order
#print axioms SparseHalfSuite.Contacts.Missing.new_type_bound
