import Rigidity_KonigSignatures
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J]

/-- At the equality price a fixed edge splits the hub into complementary
sets of equal weight. -/
theorem balanced_edge {E : I→J→Prop} [DecidableRel E] {a : V I} {b : V J} {c : V Z}
    {X : Z→Finset I} {Y : Z→Finset J} (h : CentreBlock I J Z E a b c X Y)
    (z₀ : Z) (tightCost : omitted a b (X z₀) (Y z₀)=(∑ z,c z)/2)
    {i : I} {j : J} (edge : E i j) :
    (∑ z with i∈X z,c z)=(∑ z,c z)/2 ∧ ∀ z,j∈Y z ↔ i∉X z := by
  refine ⟨half_centre_row h z₀ tightCost i ⟨j,edge⟩,?_⟩
  have bi:=(block_price h ⟨i,j,edge⟩ z₀).2 tightCost
  intro z;constructor
  · intro y x;exact h.anti z i x j y edge
  · intro no
    rcases maximum_sides E a b h.positiveL h.positiveR bi (X z) (Y z) (h.anti z) (h.maximum z) with ⟨full,_⟩|⟨full,_⟩
    · exact False.elim (no (full.symm ▸ mem_univ _))
    · exact full.symm ▸ mem_univ _
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.balanced_edge

