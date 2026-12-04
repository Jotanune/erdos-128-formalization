import Main_MinCut
import Main_RestorationPair
import HalfExtremes
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Rounding to an ordinary cut does not impose a quota on the rounded shore. -/
theorem round_fractional_cut (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (w h : V I)
    (box : ∀ i,0≤h i ∧ h i≤w i) : ∃ S : Finset I,insideCost A w S≤splitBill A w h := by
  classical
  obtain ⟨g,_,corner,_,cheap⟩:=purify_sites A sy diag w univ h box
  let S:=univ.filter (fun i=>g i=w i)
  have chosen : shore w S=g := by
    funext j;by_cases full : g j=w j
    · simp [S,shore,full]
    · have zero:=(corner j (mem_univ _)).resolve_right full
      simp only [shore,show j∉S by simpa [S] using full,if_false,zero]
  have other : shore w Sᶜ=(fun j=>w j-g j) := by
    funext j;have eq:=congrFun (shore_decomposition w S) j;rw [chosen] at eq;linarith
  exact ⟨S,by unfold insideCost;rw [chosen,other];exact cheap⟩

theorem fractional_crossing (A : M I) (sy : symm A) (w f : V I) :
    form A f (fun i=>w i-f i)=energy A w-splitBill A w f := by
  have split : form A f (fun i=>w i-f i)=form A f w-form A f f := by
    simp only [form,row,mul_sub,sum_sub_distrib]
  rw [split,form_symm sy f w,splitBill,residual_complement_cost A sy]
  change _-form A f f=_-(form A f f/2+(form A f f/2+_-_));ring

theorem complementary_cut_balance (A : M I) (sy : symm A) (diag : ∀ i,A i i=0) (w f : V I)
    (box : ∀ i,0≤f i ∧ f i≤w i) (S : Finset I) (minimum : ∀ U,insideCost A w S ≤ insideCost A w U) :
    let i:=insideCost A w S
    let loss:=splitBill A w f-i
    let κ:=form A w f-energy A w
    0≤loss ∧ 2*min (energy A f) (energy A (fun j=>w j-f j))=i+loss-|κ| := by
  intro i loss κ
  obtain ⟨U,round⟩:=round_fractional_cut A sy diag w f box
  have delta:=residual_complement_cost A sy w f
  refine ⟨sub_nonneg.mpr ((minimum U).trans round),?_⟩
  dsimp only [loss,κ,splitBill];rcases le_total (energy A f) (energy A (fun j=>w j-f j)) with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith only [delta,h] : form A w f-energy A w≤0)];ring_nf;linarith only [delta]
  · rw [min_eq_right h,abs_of_nonneg (by linarith only [delta,h] : 0≤form A w f-energy A w)];ring_nf;linarith only [delta]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.fractional_crossing
#print axioms SparseHalfSuite.Cuts.round_fractional_cut
#print axioms SparseHalfSuite.Cuts.complementary_cut_balance
