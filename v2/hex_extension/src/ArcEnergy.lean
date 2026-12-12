import ArcGraph
import ArcCost
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

namespace Sequence
variable {I : Type} (s : Sequence I n k) {a m : ℕ}

theorem distinct (a : ℕ) (short : m≤n) :
    Set.InjOn s.point (↑(Ico a (a+m)):Set ℕ):=by
  intro i hi j hj eq
  have x:=mem_Ico.mp hi
  have y:=mem_Ico.mp hj
  rcases le_total i j with u|u
  · exact s.point_repeats u (by omega) eq
  · exact (s.point_repeats u (by omega) eq.symm).symm

theorem upper (a : ℕ) (short : m≤n) (i j : ℕ) (hi : i∈Ico a (a+m)) (hj : j∈Ico a (a+m)) :
    adjacency s.label (s.point i) (s.point j) ≤ s.layout.far i j+s.layout.far j i:=by
  have small : ∀ v w,0≤s.layout.far v w:=by
    intro v w
    unfold Circle.far
    split <;> norm_num
  have both (v w : ℕ) (vw : v≤w) (d : w<v+n) :
      adjacency s.label (s.point v) (s.point w) ≤ s.layout.far v w:=by
    by_cases e : adjacent s.label (s.point v) (s.point w)
    · have h:=(s.hit vw d).mp e
      simp only [adjacency,matrixOf,if_pos e,Circle.far,if_pos h.1,le_refl]
    · rw [adjacency,matrixOf,if_neg e]
      exact small _ _
  have x:=mem_Ico.mp hi
  have y:=mem_Ico.mp hj
  rcases le_total i j with u|u
  · exact (both i j u (by omega)).trans (le_add_of_nonneg_right (small _ _))
  · rw [symmetric s.label]
    exact (both j i u (by omega)).trans (le_add_of_nonneg_left (small _ _))

variable [DecidableEq I]
def segment (a m : ℕ) : Finset I:=(Ico a (a+m)).image s.point

theorem segment_size (a : ℕ) (short : m≤n) : (s.segment a m).card=m:=by
  rw [segment,card_image_of_injOn (s.distinct a short),Nat.card_Ico,Nat.add_sub_cancel_left]

theorem segment_price (a : ℕ) (short : m≤n) :
    (∑ i∈s.segment a m,∑ j∈s.segment a m,adjacency s.label i j) ≤
      2*(∑ i∈Ico a (a+m),∑ j∈Ico a (a+m),s.layout.far i j):=by
  have inj:=s.distinct a short
  unfold segment
  simp only [sum_image inj]
  refine le_trans (sum_le_sum (fun i hi=>sum_le_sum (fun j hj=>s.upper a short i j hi hj))) ?_
  simp only [sum_add_distrib]
  have eq : (∑ i∈Ico a (a+m),∑ j∈Ico a (a+m),s.layout.far j i)=
      (∑ i∈Ico a (a+m),∑ j∈Ico a (a+m),s.layout.far i j):=sum_comm
  rw [eq,two_mul]
end Sequence

theorem shore_energy {I : Type} [Fintype I] [DecidableEq I] (A : M I) (S : Finset I) :
    energy A (shore (uniform I) S)=
      (∑ i∈S,∑ j∈S,A i j)/((Fintype.card I:ℝ)^2*2):=by
  have g (i:I) : row A (shore (uniform I) S) i=(∑ j∈S,A i j)/(Fintype.card I:ℝ):=by
    simp only [row,shore,uniform,orderR,mul_ite,mul_zero,mul_one_div,←sum_filter,
      filter_mem_eq_inter,univ_inter,sum_div]
  unfold energy R4Rounding.cost form
  simp only [g,shore,uniform,orderR,ite_mul,zero_mul,←sum_filter,
    filter_mem_eq_inter,univ_inter,←mul_sum,←sum_div]
  ring

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.distinct
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.upper
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.segment_size
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.segment_price
#print axioms SparseHalfSuite.Graphon.Third.Arc.shore_energy
