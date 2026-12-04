import Inertia_SparseBalanceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Balance
open Cuts PentagonGluing
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem balanced_optima {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) :
    ∃ (p : V {c // PriceCandidate A w c}) (κ : ℝ),capacities p ∧ (activeChoices p).card≤Fintype.card I ∧
      (∀ i,mixture (fun c=>slackField A (labelHalf w c.val) (labelPrice A w c.val)) p i=κ) ∧
      κ=average p (fun c=>labelPrice A w c.val)/2-2*beta A w ∧
      ∀ i,4*beta A w≤row A (fun j=>average p (fun c=>labelHalf w c.val j)) i := by
  obtain ⟨p,κ,law,size,equal⟩:=sparse_optimal_slack sy diag nn hw positive maximum
  refine ⟨p,κ,law,size,equal,?_⟩
  apply balanced_field_identity w hw p law (fun c=>labelHalf w c.val) (fun c=>labelPrice A w c.val)
      (fun c=>c.property.1) (fun c=>c.property.2.2.2) (fun c=>c.property.2.1)
  exact equal

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.balanced_optima
