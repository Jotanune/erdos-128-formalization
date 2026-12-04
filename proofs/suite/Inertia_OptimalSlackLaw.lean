import Inertia_SlackEndpoints
import Inertia_TangentAlternative
import Inertia_SlackBalance
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev PriceLabel (I : Type):=Finset I × I × I
def labelHalf (w : V I) (c : PriceLabel I):=fillBranch w c.1 c.2.1
def labelPrice (A : M I) (w : V I) (c : PriceLabel I):=row A (labelHalf w c) c.2.2
def PriceCandidate (A : M I) (w : V I) (c : PriceLabel I):Prop:=
  labelHalf w c∈halves w ∧ energy A (labelHalf w c)=beta A w ∧
  (partialSites w (labelHalf w c)).card≤1 ∧ LegalThreshold A w (labelHalf w c) (labelPrice A w c)

theorem legal_label_direction [Nonempty I] {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) (v : V I) (tan : ∑ i,v i=0) :
    ∃ c : {c // PriceCandidate A w c},0≤∑ i,v i*slackField A (labelHalf w c.val) (labelPrice A w c.val) i := by
  obtain ⟨f,hf,paid,ext,θ,legal,direction⟩:=extreme_slack_direction sy diag nn hw positive maximum v tan
  obtain ⟨j,l,d⟩:=finite_slack_endpoints hw positive hf v legal direction
  obtain ⟨S,r,_,_,eq,_⟩:=extreme_branch_label hw hf ext
  let c : PriceLabel I:=(S,r,j)
  have fEq : labelHalf w c=f:=eq.symm
  have tEq : labelPrice A w c=row A f j:=by change row A (labelHalf w c) j=_;rw [fEq]
  have ok : PriceCandidate A w c:=by unfold PriceCandidate;rw [fEq,tEq];exact ⟨hf,paid,ext,l⟩
  refine ⟨⟨c,ok⟩,?_⟩;change 0≤∑ i,v i*slackField A (labelHalf w c) (labelPrice A w c) i
  rw [fEq,tEq];exact d

noncomputable instance candidateFintype (A : M I) (w : V I) : Fintype {c // PriceCandidate A w c}:=Fintype.ofFinite _

theorem optimal_slack_law [Nonempty I] {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (maximum : LocalMaximum A w) :
    ∃ (p : V {c // PriceCandidate A w c}) (κ : ℝ),capacities p ∧
      ∀ i,mixture (fun c=>slackField A (labelHalf w c.val) (labelPrice A w c.val)) p i=κ :=
  tangent_alternative _ (legal_label_direction sy diag nn hw positive maximum)

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.legal_label_direction
#print axioms SparseHalfSuite.Balance.optimal_slack_law
