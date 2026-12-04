import Rigidity_KonigActive
open Finset R3Spectral
namespace SparseHalfSuite.Transport
noncomputable section
variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z] [DecidableEq I] [DecidableEq J]

/-- The measured degree and maximum-neighbourhood hypotheses give both the
exact opposite-edge energy and the minimum active block mass. -/
theorem opposite_block_budget (E : I→J→Prop) [DecidableRel E] (a : V I) (b : V J) (c : V Z)
    (an : ∀ i,0<a i) (bn : ∀ j,0<b j) (X : Z→Finset I) (Y : Z→Finset J)
    (anti : ∀ z,∀ i∈X z,∀ j∈Y z,¬E i j)
    (maximum : ∀ z (U : Finset I) (V : Finset J),(∀ i∈U,∀ j∈V,¬E i j) →
      (∑ i∈U,a i)+(∑ j∈V,b j)≤(∑ i∈X z,a i)+∑ j∈Y z,b j)
    (left : ∀ i,(∑ j with E i j,b j)+(∑ z with i∈X z,c z)=∑ z,c z)
    (right : ∀ j,(∑ i with E i j,a i)+(∑ z with j∈Y z,c z)=∑ z,c z) :
    ∃ (r : ℝ) (u : I×J→ℝ), Subplan E a b u ∧ r=(∑ j,incoming u j) ∧
      (∀ z,r=(∑ i∈(X z)ᶜ,a i)+∑ j∈(Y z)ᶜ,b j) ∧
      oppositeEnergy E a b=(∑ z,c z)*r/2 ∧ oppositeEnergy E a b≤r^2 ∧
      ((∃ i j,E i j) → (∑ z,c z)/2≤r) := by
  obtain ⟨u,plan,tight,sl,st⟩:=maximum_neighbour_transport E a b (fun i=>(an i).le) (fun j=>(bn j).le) X Y anti maximum
  let r:=∑ j,incoming u j
  have saturated:=opposite_saturation E a b c an bn X Y u plan sl st left right
  have energy:=opposite_energy_identity E a b c X Y u left right tight
  have bound:=opposite_capacity_square E a b u plan saturated
  refine ⟨r,u,plan,rfl,tight,energy,bound,?_⟩
  rintro ⟨i,j,e⟩
  have small : incoming u j≤r := single_le_sum (f:=incoming u) (fun t _=>sum_nonneg fun k _=>plan.1 _) (mem_univ j)
  have full:=(saturated i j e).2
  have positive : 0<r := (bn j).trans_le (full ▸ small)
  apply le_of_mul_le_mul_right (a:=r)
  · change (∑ z,c z)/2*r≤r*r
    calc
      _ = oppositeEnergy E a b := by rw [energy];ring
      _ ≤ _ := by simpa [r,pow_two] using bound
  · exact positive
end
end SparseHalfSuite.Transport
#print axioms SparseHalfSuite.Transport.opposite_block_budget

