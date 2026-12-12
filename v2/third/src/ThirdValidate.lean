import ThirdCatalogue
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem checked : records.all good = true := by decide +kernel
theorem accepted {E : Rel₁₂} (sy : Symmetric E) (ir : Irreflexive E)
    {q : ℕ} (h : Prefix E q 12) (acc : accept q=true) :
    ∃ (k : V₁₂) (π : Equiv.Perm V₁₂),∀ i j,j∈censusRows k i ↔ E (π i) (π j) := by
  obtain ⟨e,he,test⟩:=List.any_eq_true.mp acc
  rw [beq_iff_eq] at test
  subst q
  exact ⟨e.2.1,represented sy ir h (reps_valid e.2.1) (List.all_eq_true.mp checked e he)⟩

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.checked
#print axioms SparseHalfSuite.Graphon.Third.Census.accepted
