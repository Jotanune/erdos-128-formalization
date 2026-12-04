import Main_RegionalFill
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
noncomputable section
variable {I : Type} [Fintype I] {A : M I} {w : V I}

/-- For two disjoint sections, the common remainder is charged only once in the mean. -/
theorem round_pair (sy : symm A) (nn : ∀ i j,0 ≤ A i j) (hw : capacities w) {d : ℝ}
    (degree : ∀ i,row A w i ≤ d) (p q u : V I) (p0 : ∀ i,0 ≤ p i)
    (q0 : ∀ i,0 ≤ q i) (u0 : ∀ i,0 ≤ u i) (sum : ∀ i,p i+q i+u i=w i) :
    beta A w ≤ (energy A p+energy A q)/2+d*((∑ i,u i)+|(∑ i,p i)-∑ i,q i|)/4 := by
  classical
  let halfU (s : V I) (i : I) := s i+(1/2)*u i
  have P := round_section sy nn hw degree (halfU p)
    (fun i=>by dsimp [halfU];linarith only [p0 i,u0 i])
    (fun i=>by dsimp [halfU];linarith only [sum i,q0 i,u0 i])
  have Q := round_section sy nn hw degree (halfU q)
    (fun i=>by dsimp [halfU];linarith only [q0 i,u0 i])
    (fun i=>by dsimp [halfU];linarith only [sum i,p0 i,u0 i])
  have mass : (∑ i,(p i+q i+u i))=∑ i,w i := sum_congr rfl (fun i _=>sum i)
  simp only [sum_add_distrib,hw.2] at mass
  have deficit : max 0 (1/2-∑ i,halfU p i)+max 0 (1/2-∑ i,halfU q i)=
      |(∑ i,p i)-∑ i,q i|/2 := by
    simp only [halfU,sum_add_distrib,←mul_sum]
    rcases le_total (∑ i,p i) (∑ i,q i) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (by linarith),max_eq_left (by linarith)];linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (by linarith),max_eq_right (by linarith)];linarith
  have bill (s : V I) := R4Rounding.splitCost A sy s u 1 (1/2)
  simp only [one_mul,one_pow] at bill
  have bound : form A u w ≤ (∑ i,u i)*d := by
    unfold form;rw [sum_mul]
    exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (degree i) (u0 i)
  have f (i : I) : row A w i=row A p i+row A q i+row A u i := by
    unfold row;simp_rw [←sum];simp only [mul_add,sum_add_distrib]
  have split : form A u w=form A u p+form A u q+form A u u := by
    unfold form;simp_rw [f];simp only [mul_add,sum_add_distrib]
  have nonneg : 0 ≤ form A u u := sum_nonneg fun i _=>mul_nonneg (u0 i)
    (sum_nonneg fun j _=>mul_nonneg (nn i j) (u0 j))
  rw [split,form_symm sy u p,form_symm sy u q] at bound
  have add := add_le_add P Q
  rw [show energy A (halfU p)=_ from bill p,show energy A (halfU q)=_ from bill q] at add
  have charge := congrArg (fun t : ℝ=>d*t) deficit
  dsimp only at charge
  unfold energy R4Rounding.cost at *
  nlinarith only [add,charge,bound,nonneg]

theorem larger_section (sy : symm A) (nn : ∀ i j,0 ≤ A i j) (hw : capacities w) {d b : ℝ}
    (d0 : 0≤d) (degree : ∀ i,row A w i ≤ d) (p q u : V I) (p0 : ∀ i,0 ≤ p i)
    (q0 : ∀ i,0 ≤ q i) (u0 : ∀ i,0 ≤ u i) (sum : ∀ i,p i+q i+u i=w i)
    (ep : energy A p≤b) (eq : energy A q≤b) :
    beta A w≤b+d*(∑ i,u i)/2 := by
  have mass : (∑ i,(p i+q i+u i))=∑ i,w i := sum_congr rfl (fun i _=>sum i)
  simp only [sum_add_distrib,hw.2] at mass
  have residual : 0≤∑ i,u i := sum_nonneg fun i _=>u0 i
  have one (s : V I) (s0 : ∀ i,0≤s i) (sw : ∀ i,s i≤w i) (bill : energy A s≤b)
      (large : 1/2-(∑ i,s i)≤(∑ i,u i)/2) : beta A w≤b+d*(∑ i,u i)/2 := by
    have round := round_section sy nn hw degree s s0 sw
    have incr := mul_le_mul_of_nonneg_left (max_le (by linarith : 0≤(∑ i,u i)/2) large) d0
    linarith only [round,incr,bill]
  rcases le_total (∑ i,q i) (∑ i,p i) with h|h
  · exact one p p0 (fun i=>by linarith only [sum i,q0 i,u0 i]) ep (by linarith only [mass,h])
  · exact one q q0 (fun i=>by linarith only [sum i,p0 i,u0 i]) eq (by linarith only [mass,h])
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.round_pair
#print axioms SparseHalfSuite.TraceCut.larger_section

