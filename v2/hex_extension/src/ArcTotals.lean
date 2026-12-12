import ArcGraph
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

namespace Sequence
variable {I : Type} (s : Sequence I n k)

theorem one_way {i j : ℕ} (e : i<j) (hj : j<n) :
    s.layout.count i j+s.layout.count j i+adjacency s.label (s.point i) (s.point j)=1:=by
  have v:=s.layout.complement _ _ e
  have a : adjacent s.label (s.point i) (s.point j) ↔
      s.layout.f i+k≤s.layout.f j ∧ s.layout.f j<s.layout.f i+2*k:=
    s.hit e.le (by omega)
  rw [adjacency,matrixOf,if_congr a rfl rfl]
  exact v

theorem two_way {i j : ℕ} (hi : i<n) (hj : j<n) :
    s.layout.count i j+s.layout.count j i+adjacency s.label (s.point i) (s.point j)=
      (if i=j then (1:ℝ) else 0)+1:=by
  rcases lt_trichotomy i j with e|e|e
  · rw [if_neg e.ne,zero_add]
    exact s.one_way e hj
  · rw [e,diagonal,if_pos rfl,Circle.count,if_pos le_rfl,Circle.near,if_pos (by have a:=s.positive;omega)]
    ring
  · rw [if_neg e.ne',zero_add,add_comm (s.layout.count i j),symmetric s.label]
    exact s.one_way e hi

theorem count_row {i : ℕ} (hi : i<n) :
    s.layout.length i+(∑ j∈range n,s.layout.count j i)+
    (∑ j∈range n,adjacency s.label (s.point i) (s.point j))=(n:ℝ)+1:=by
  rw [s.layout.length_count hi,←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ j∈range n,((if i=j then (1:ℝ) else 0)+1) :=
      sum_congr rfl fun j hj=>s.two_way hi (mem_range.mp hj)
    _ = _ := by simp [sum_add_distrib,hi,add_comm]

theorem total :
    2*(∑ i∈range n,s.layout.length i)+
      (∑ i∈range n,∑ j∈range n,adjacency s.label (s.point i) (s.point j))=(n:ℝ)*(n+1):=by
  have eq:=sum_congr (s₁:=range n) rfl (fun i hi=>s.count_row (mem_range.mp hi))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at eq
  have f : (∑ i∈range n,∑ j∈range n,s.layout.count j i)=∑ i∈range n,s.layout.length i:=by
    rw [sum_comm]
    exact sum_congr rfl fun i hi=>(s.layout.length_count (mem_range.mp hi)).symm
  rw [f] at eq
  linarith only [eq]

variable [Fintype I]

theorem enum_sum (g : I→ℝ) : (∑ j∈range n,g (s.point j))=∑ v,g v:=by
  rw [←Fin.sum_univ_eq_sum_range (fun j=>g (s.point j)) n,←Equiv.sum_comp s.site g]
  apply sum_congr rfl
  intro i _
  have f : s.point i=s.site i:=by
    unfold point
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [f]

theorem credit (low : ∀ i,(∑ j,adjacency s.label i j)<(Fintype.card I:ℝ)*(2/5)) :
    (n:ℝ)*(3*n/10+1/2)<∑ i∈range n,s.layout.length i:=by
  have size : Fintype.card I=n:=(Fintype.card_congr s.site).symm.trans (Fintype.card_fin _)
  have f (i : ℕ) : (∑ j∈range n,adjacency s.label (s.point i) (s.point j))<(n:ℝ)*(2/5):=by
    rw [s.enum_sum (adjacency s.label (s.point i))]
    simpa only [size] using low (s.point i)
  have all:=sum_lt_sum_of_nonempty (s:=range n) (nonempty_range_iff.mpr s.size.ne') (fun i _=>f i)
  simp only [sum_const,card_range,nsmul_eq_mul] at all
  linarith only [s.total,all]
end Sequence

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.one_way
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.two_way
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.count_row
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.total
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.enum_sum
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.credit
