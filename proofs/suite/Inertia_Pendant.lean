import Inertia_Contacts
namespace SparseHalfSuite.Contacts.Pendant
def block : Block := ⟨[50,5,10,20,9,1],[
  [0,0,0,0,0,2],
  [0,0,2,0,-2,2],
  [0,2,0,0,0,-2],
  [0,0,0,0,2,-2],
  [0,-2,0,2,0,2],
  [2,2,-2,-2,2,-4]]⟩
def masks : List Nat := [2,4,8,16,18,32,34,36,40,42,48,52]
def edges : List (Nat × Nat) := [(2,4),(2,8),(2,32),(2,40),(2,48),(2,52),(4,8),(4,16),(4,18),(4,34),(4,42),(8,16),(8,18),(8,48),(8,52),(16,32),(16,34),(16,36),(16,42),(18,32),(18,36),(18,40),(18,42),(18,52),(32,42),(32,52),(36,40),(36,42),(40,52),(42,52)]
set_option maxRecDepth 8192 in
theorem inverse_exact : squareInverse block = true := by decide
set_option maxRecDepth 8192 in
theorem masks_exact : newMasks block = masks := by decide
set_option maxRecDepth 8192 in
theorem pairs_exact : pairs block masks = edges := by decide
set_option maxRecDepth 8192 in
theorem clique_order : maxClique edges masks = 4 := by decide
theorem new_type_bound {c : List Nat} (sub : c.Sublist (newMasks block))
    (ok : c.Pairwise fun i j=>(i,j)∈pairs block (newMasks block)) : c.length ≤ 4 := by
  rw [masks_exact] at sub ok
  rw [pairs_exact] at ok
  rw [←clique_order]
  exact size_bound sub ok
end SparseHalfSuite.Contacts.Pendant
#print axioms SparseHalfSuite.Contacts.Pendant.inverse_exact
#print axioms SparseHalfSuite.Contacts.Pendant.masks_exact
#print axioms SparseHalfSuite.Contacts.Pendant.pairs_exact
#print axioms SparseHalfSuite.Contacts.Pendant.clique_order
#print axioms SparseHalfSuite.Contacts.Pendant.new_type_bound
