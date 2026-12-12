import Main_ForestCutTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel
noncomputable section

def near : Fin 12→Finset (Fin 12) := ![{1,2,3,4},{0,5,6,7},{0,5,6,8},{0,5,9,10},{0,7,9,11},{1,2,3,11},{1,2,9,10},{1,4,8,10},{2,7,9,11},{3,4,6,8},{3,6,7,11},{4,5,8,10}]
def A (i j : Fin 12) : ℝ := if j∈near i then 1 else 0
def laws (s t : ℝ) : Fin 12→ℝ :=
  ![s,1/6-s,s,1/6-t,t,1/6-s,t,1/6-t,1/6-t,1/6-s,s,t]

theorem neighbours_exact : (∀ i j,j∈near i ↔ i∈near j) ∧ (∀ i,i∉near i) ∧ (∀ i,(near i).card=4) ∧
    ∀ i j k,j∈near i → k∈near j → i∉near k := by decide +kernel

theorem row_sum (w : V (Fin 12)) (i : Fin 12) : row A w i=∑ j∈near i,w j := by
  classical
  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp
  simp only [row,A,ite_mul,one_mul,zero_mul,←Finset.sum_filter,eq]

theorem total_degree (w : V (Fin 12)) : (∑ i,row A w i)=4*(∑ i,w i) := by
  have sym i j : A i j=A j i := by unfold A;simp only [neighbours_exact.1 i j]
  have four (i : Fin 12) : (∑ j,A i j)=4 := by
    have r:=row_sum (fun _=>1) i
    simpa [row,neighbours_exact.2.2.1] using r
  change (∑ i,∑ j,A i j*w j)=_
  rw [Finset.sum_comm];simp_rw [←sum_mul]
  have f (i : Fin 12) : (∑ j,A j i)=4 := by simp_rw [sym _ i];exact four i
  simp_rw [f];rw [mul_sum]

theorem fixed_degrees (w : V (Fin 12)) (hw : capacities w) (low : ∀ i,1/3≤row A w i) :
    ∀ i,row A w i=1/3 := by
  have total:=total_degree w;rw [hw.2,mul_one] at total
  have sum : (∑ i,(row A w i-1/3))=0 := by rw [sum_sub_distrib,total];norm_num
  have zero := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈(univ : Finset (Fin 12)))=>sub_nonneg.mpr (low i))).mp sum
  exact fun i=>sub_eq_zero.mp (zero i (mem_univ i))

end
end SparseHalfSuite.ChvatalModel
#print axioms SparseHalfSuite.ChvatalModel.neighbours_exact
#print axioms SparseHalfSuite.ChvatalModel.row_sum
#print axioms SparseHalfSuite.ChvatalModel.total_degree
#print axioms SparseHalfSuite.ChvatalModel.fixed_degrees
