import ArcPeriod
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

namespace Circle
variable (c : Circle n k)

theorem early {a b i : ℕ} (ai : a≤ i) (ib : i<b) (short : b≤a+n)
    (yes : c.f i+k≤c.f (b-1)) :
    (∑ j∈Ico a b,c.far i j)=b-(i:ℝ)-c.length i:=by
  have pos:=c.kpos
  have left : (∑ j∈Ico a i,c.far i j)=0:=by
    apply sum_eq_zero
    intro j hj
    exact if_neg (by have d:=c.mono (mem_Ico.mp hj).2.le;omega)
  have right : (∑ j∈Ico b (i+n),c.near i j)=0:=by
    apply sum_eq_zero
    intro j hj
    exact if_neg (by have d:=c.mono (show b-1≤j by have h:=(mem_Ico.mp hj).1;omega);omega)
  have all : (∑ j∈Ico i b,c.near i j)+(∑ j∈Ico i b,c.far i j)=b-(i:ℝ):=by
    rw [←sum_add_distrib]
    simp only [c.near_far,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub ib.le]
  unfold length
  rw [←sum_Ico_consecutive _ ai ib.le,←sum_Ico_consecutive _ ib.le (by omega : b≤ i+n),left,right]
  linarith only [all]

theorem late {a b i : ℕ} (no : c.f (b-1)<c.f i+k) :
    (∑ j∈Ico a b,c.far i j)=0:=by
  apply sum_eq_zero
  intro j hj
  exact if_neg (by have d:=c.mono (show j≤b-1 by have h:=(mem_Ico.mp hj).2;omega);omega)

theorem threshold (a b : ℕ) (ab : a≤b) :
    ∃ r, a≤r ∧ r≤b ∧ (∀ i∈Ico a r,c.f i+k≤c.f (b-1)) ∧ (∀ i∈Ico r b,c.f (b-1)<c.f i+k):=by
  have good : ∃ i,a≤ i ∧ c.f (b-1)<c.f i+k:=by
    have d:=c.mono (by omega : b-1≤b)
    have h:=c.kpos
    exact ⟨b,ab,by omega⟩
  let r:=Nat.find good
  have hr : a≤r ∧ c.f (b-1)<c.f r+k:=Nat.find_spec good
  have rb : r≤b:=by
    apply Nat.find_min' good
    have d:=c.mono (by omega : b-1≤b)
    have h:=c.kpos
    exact ⟨ab,by omega⟩
  refine ⟨r,hr.1,rb,?_,?_⟩
  · intro i hi
    have h:=Nat.find_min good (mem_Ico.mp hi).2
    exact le_of_not_gt (fun less=>h ⟨(mem_Ico.mp hi).1,less⟩)
  · intro i hi
    exact hr.2.trans_le (Nat.add_le_add_right (c.mono (mem_Ico.mp hi).1) _)

end Circle

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.early
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.late
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.threshold
