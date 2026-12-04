import Inertia_UpperLaw
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I : Type} [Fintype I]

def excessField (A : M I) (f : V I) (θ : ℝ) (i : I):=max 0 (row A f i-θ)

theorem cross_payment (A : M I) {w f g : V I} (hf : f∈halves w) (hg : g∈halves w)
    {θ : ℝ} (legal : LegalThreshold A w f θ) :
    form A g f-2*energy A f=
    ∑ i,((w i-g i)*slackField A f θ i+g i*excessField A f θ i) := by
  have split (i : I):row A f i=θ-slackField A f θ i+excessField A f θ i:=by
    rcases le_total (row A f i) θ with low|high
    · simp [slackField,excessField,max_eq_left (sub_nonpos.mpr low),max_eq_right (sub_nonneg.mpr low)]
    · simp [slackField,excessField,max_eq_left (sub_nonpos.mpr high),max_eq_right (sub_nonneg.mpr high)]
  have game (i : I):g i*row A f i+w i*slackField A f θ i-g i*θ=
      (w i-g i)*slackField A f θ i+g i*excessField A f θ i:=by
    linear_combination g i*(split i)
  have pay:=slack_payment hf legal
  rw [←sum_congr rfl (fun i _=>game i),sum_sub_distrib,sum_add_distrib,←sum_mul,hg.2,pay]
  change (∑ i,g i*row A f i)-2*energy A f=_
  ring

theorem interaction_fills (A : M I) {w f g : V I} (hf : f∈halves w) (hg : g∈halves w)
    {θ : ℝ} (legal : LegalThreshold A w f θ) :
    0≤form A g f-2*energy A f ∧ (form A g f-2*energy A f≤0 →
      ∀ i,0<slackField A f θ i → g i=w i) := by
  let l i:=slackField A f θ i
  let a i:=excessField A f θ i
  let b i:=(w i-g i)*l i+g i*a i
  have nn i:0≤b i:=add_nonneg (mul_nonneg (sub_nonneg.mpr (hg.1 i).2) (le_max_left _ _))
    (mul_nonneg (hg.1 i).1 (le_max_left _ _))
  have bill:form A g f-2*energy A f=∑ i,b i:=cross_payment A hf hg legal
  refine ⟨bill ▸ sum_nonneg (fun i _=>nn i),?_⟩
  intro zero i pos
  have cap:=(single_le_sum (f:=b) (fun j _=>nn j) (mem_univ i)).trans (bill.symm.trans_le zero)
  apply le_antisymm (hg.1 i).2
  apply le_of_not_gt;intro room
  have gain : 0<(w i-g i)*l i:=mul_pos (sub_pos.mpr room) pos
  have add : 0≤g i*a i:=mul_nonneg (hg.1 i).1 (le_max_left _ _)
  exact (not_lt_of_ge cap) (add_pos_of_pos_of_nonneg gain add)
end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.cross_payment
#print axioms SparseHalfSuite.Balance.interaction_fills
