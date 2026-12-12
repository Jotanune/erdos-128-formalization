import ArcBill
import ArcPrefix
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

theorem triangle (a d : ℕ) (u : ℝ) :
    (∑ i∈Ico a (a+d), (u-(i:ℝ)))=d*(u-a)-d*((d:ℝ)-1)/2:=by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [sum_range_succ,ih]
    push_cast
    ring

namespace Circle
variable (c : Circle n k)

theorem bill (a m : ℕ) (small : m≤n) :
    ∃ d≤m,(∑ i∈Ico a (a+m),∑ j∈Ico a (a+m),c.far i j)=
    (d:ℝ)*m-d*((d:ℝ)-1)/2-(∑ i∈Ico a (a+d),c.length i):=by
  obtain ⟨r,ar,rb,head,tail⟩:=c.threshold a (a+m) (by omega)
  let d:=r-a
  have eq : r=a+d:=by dsimp [d];omega
  have hz : (∑ i∈Ico r (a+m),∑ j∈Ico a (a+m),c.far i j)=0:=by
    exact sum_eq_zero fun i hi=>c.late (tail i hi)
  refine ⟨d,by omega,?_⟩
  rw [←sum_Ico_consecutive _ ar rb,hz,add_zero]
  have early : (∑ i∈Ico a r,∑ j∈Ico a (a+m),c.far i j)=
      ∑ i∈Ico a r,(((a+m:ℕ):ℝ)-i-c.length i):=by
    apply sum_congr rfl
    intro i hi
    exact c.early (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans_le rb)
      (by omega) (head i hi)
  rw [early,eq,sum_sub_distrib,triangle]
  push_cast
  ring

theorem cheap {m : ℕ} (even : n=m+m) (credit : (n:ℝ)*(3*n/10+1/2)<∑ i∈range n,c.length i) :
    ∃ a,(∑ i∈Ico a (a+m),∑ j∈Ico a (a+m),c.far i j)<(n:ℝ)^2/50:=by
  obtain ⟨a,_,q,hq,pref⟩:=c.start credit
  obtain ⟨d,dm,counted⟩:=c.bill a m (by omega)
  have size : (n:ℝ)=m+(m:ℝ):=by exact_mod_cast even
  have pos : (0:ℝ)<n:=by exact_mod_cast c.npos
  refine ⟨a,?_⟩
  by_cases zero : d=0
  · rw [counted,zero]
    simp
    positivity
  have big : (d:ℝ)*(3*n/10+1/2)<d*q:=mul_lt_mul_of_pos_left hq (by positivity)
  have value:=pref d (by omega)
  rw [counted,show (m:ℝ)=(n:ℝ)/2 by linarith only [size]]
  linarith only [big,value,sq_nonneg ((d:ℝ)-n/5)]
end Circle

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.triangle
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.bill
#print axioms SparseHalfSuite.Graphon.Third.Arc.Circle.cheap
