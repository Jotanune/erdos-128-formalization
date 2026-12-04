import Main_ForestGraphCoordinates
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem residual_complement_cost (A : M I) (sym : symm A) (r h : V I) :
    energy A (fun i=>r i-h i)=energy A h+energy A r-form A r h := by
  have eq := R4Rounding.splitCost A sym r h 1 (-1)
  simp only [one_mul,one_pow,neg_one_mul,mul_neg,neg_mul] at eq
  change energy A (fun i=>r i+ -h i)=_ at eq
  simp only [sub_eq_add_neg,energy] at *;linarith only [eq]

/-- An independent anchor and either orientation of the very same
residual half give feasible halves on the original simplex. -/
theorem anchored_complement (A : M I) (sym : symm A) {w : V I} (hw : capacities w) (a r h : V I)
    (an : ∀ i,0≤a i) (ind : energy A a=0) (room : ∀ i,a i+r i≤w i)
    (bounds : ∀ i,0≤h i ∧ h i≤r i) (quota : (∑ i,h i)=(∑ i,r i)/2)
    (same : (∑ i,a i)+(∑ i,r i)/2=1/2) :
    let k i:=r i-h i
    (fun i=>a i+h i)∈halves w ∧ (fun i=>a i+k i)∈halves w ∧
    beta A w≤energy A h+min (form A a h) (energy A r+form A a r-form A r h-form A a h) := by
  intro k
  have left : (fun i=>a i+h i)∈halves w := ⟨fun i=>⟨add_nonneg (an i) (bounds i).1,
    (add_le_add_left (bounds i).2 _).trans (room i)⟩,by rw [sum_add_distrib,quota,same]⟩
  have right : (fun i=>a i+k i)∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (an i) (sub_nonneg.mpr (bounds i).2),?_⟩,?_⟩
    · exact (add_le_add_left (sub_le_self _ (bounds i).1) _).trans (room i)
    · simp only [k,sum_add_distrib,sum_sub_distrib];linarith only [quota,same]
  have pay (g : V I) : energy A (fun i=>a i+g i)=energy A g+form A a g := by
    have e:=R4Rounding.splitCost A sym a g 1 1
    simp only [one_mul,one_pow,mul_one] at e
    change energy A (fun i=>a i+g i)=energy A a+energy A g+form A a g at e;simpa only [ind,zero_add] using e
  have c : form A a k=form A a r-form A a h := by
    unfold form row k;simp only [mul_sub,sum_sub_distrib]
  have b1:=beta_le (A:=A) hw left;have b2:=beta_le (A:=A) hw right
  rw [pay] at b1 b2;rw [c,residual_complement_cost A sym] at b2
  refine ⟨left,right,?_⟩
  rw [←min_add_add_left];apply le_min b1;linarith only [b2]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.residual_complement_cost
#print axioms SparseHalfSuite.Cuts.anchored_complement
