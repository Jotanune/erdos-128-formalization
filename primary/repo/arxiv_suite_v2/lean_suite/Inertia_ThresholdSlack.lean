import Inertia_Balance
import HalfExtremes
open Finset R3Spectral
namespace SparseHalfSuite.Balance
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def LegalThreshold (A : M I) (w f : V I) (t : ℝ) : Prop :=
  (∀ i,0<f i → row A f i≤t) ∧ (∀ i,f i<w i → t≤row A f i)

def slackField (A : M I) (f : V I) (t : ℝ) (i : I) := max 0 (t-row A f i)

theorem legal_threshold_exists {A : M I} (sy : symm A) (diag : ∀ i,A i i=0)
    (nn : ∀ i j,0≤A i j) {w f : V I} (hf : f∈halves w)
    (best : ∀ g∈halves w,energy A f≤energy A g) : ∃ t,LegalThreshold A w f t := by
  classical
  let used:=univ.filter (fun i=>0<f i)
  have nonempty : used.Nonempty := by
    by_contra h
    have zero (i : I) : f i=0:=le_antisymm (le_of_not_gt fun hi=>h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (hf.1 i).1
    have mass:=hf.2
    simp only [zero,sum_const_zero] at mass
    norm_num at mass
  obtain ⟨v,hv,top⟩:=used.exists_max_image (row A f) nonempty
  have full : 0<f v := (mem_filter.mp hv).2
  refine ⟨row A f v,fun i hi=>top i (mem_filter.mpr ⟨mem_univ _,hi⟩),?_⟩
  intro i room
  by_cases same : v=i
  · rw [same]
  · exact first_order_half sy diag nn hf best same full room

omit [DecidableEq I] in
theorem slack_payment {A : M I} {w f : V I} (hf : f∈halves w) {t : ℝ} (legal : LegalThreshold A w f t) :
    (∑ i,w i*slackField A f t i)=t/2-2*energy A f := by
  have point (i : I):w i*slackField A f t i=f i*(t-row A f i) := by
    by_cases active : f i=w i
    · by_cases used : 0<f i
      · rw [slackField,max_eq_right (sub_nonneg.mpr (legal.1 i used)),active]
      · have zero:=le_antisymm (le_of_not_gt used) (hf.1 i).1
        simp [←active,zero]
    · have h:=sub_nonpos.mpr (legal.2 i (lt_of_le_of_ne (hf.1 i).2 active))
      rw [slackField,max_eq_left h,mul_zero]
      by_cases used : 0<f i
      · rw [sub_eq_zero.mpr (le_antisymm (by linarith only [h]) (legal.1 i used)),mul_zero]
      · simp [le_antisymm (le_of_not_gt used) (hf.1 i).1]
  simp_rw [point,mul_sub]
  rw [sum_sub_distrib,←sum_mul,hf.2]
  change 1/2*t-(∑ i,f i*row A f i)=t/2-2*((∑ i,f i*row A f i)/2)
  ring

end
end SparseHalfSuite.Balance
#print axioms SparseHalfSuite.Balance.legal_threshold_exists
#print axioms SparseHalfSuite.Balance.slack_payment
