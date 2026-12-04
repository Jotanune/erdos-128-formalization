import Rigidity_MissingPairs
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

def marked (b : V I) (k l : I→Fin 5) (j : Fin 5) (v : I) :=
  (if j=k v then b v else 0)+(if j=l v then b v else 0)

def coreMark (a : Fin 5→V I) (j : Fin 5) (v : I) := a (j+4) v+a (j+1) v

omit [Fintype I] in
theorem two_marks (b : V I) (k l : I→Fin 5) (nd : ∀ v,k v≠l v) (b0 : ∀ v,0≤b v)
    (j : Fin 5) (v : I) : 0≤marked b k l j v ∧ marked b k l j v≤b v := by
  by_cases hk : j=k v <;> by_cases hl : j=l v
  · exact False.elim (nd v (hk.symm.trans hl))
  all_goals simp [marked,hk,hl,b0 v,nd v,(nd v).symm]

omit [Fintype I] in
theorem mark_sum (b : V I) (k l : I→Fin 5) (v : I) (p : Fin 5→ℝ) :
    (∑ j,marked b k l j v*p j)=b v*(p (k v)+p (l v)) := by
  simp [marked,add_mul,ite_mul,sum_add_distrib,mul_add]

theorem mark_internal (A : M I) (tf : R4Sphere.TF A) (b : V I) (k l : I→Fin 5)
    (nd : ∀ v,k v≠l v) (b0 : ∀ v,0≤b v) :
    (∑ j,energy A (marked b k l j))≤2*energy A b := by
  have point j v := mul_le_mul_of_nonneg_left (row_mono (A:=A) (fun u t=>by
    rcases tf.entries u t with z|o <;> simp [*]) (fun i=>(two_marks b k l nd b0 j i).2) v)
    (two_marks b k l nd b0 j v).1
  have bill := sum_le_sum (s:=univ) (fun j _=>sum_le_sum (s:=univ) (fun v _=>point j v))
  rw [sum_comm (f:=fun j v=>marked b k l j v*row A b v)] at bill
  have sums v : (∑ j,marked b k l j v*row A b v)=2*(b v*row A b v) := by
    rw [mark_sum b k l v (fun _=>row A b v)];ring
  simp_rw [sums] at bill
  unfold energy R4Rounding.cost form
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←mul_sum] at bill
  linarith only [bill]

theorem cross_price (A : M I) (a : Fin 5→V I) (b : V I) (k l : I→Fin 5) :
    (∑ j,form A (marked b k l j) (coreMark a j))=
    ∑ v,b v*(labelPrice (fun i=>row A (a i) v) (k v)+labelPrice (fun i=>row A (a i) v) (l v)) := by
  have roweq j v : row A (coreMark a j) v=labelPrice (fun i=>row A (a i) v) j := by
    simp [row,coreMark,labelPrice,mul_add,sum_add_distrib]
  unfold form
  rw [sum_comm]
  apply sum_congr rfl;intro v _
  simp_rw [roweq];exact mark_sum b k l v _

theorem label_cost (A : M I) (tf : R4Sphere.TF A) (a : Fin 5→V I) (b : V I)
    (k l : I→Fin 5) (nd : ∀ v,k v≠l v) (b0 : ∀ v,0≤b v) (free : ∀ j,energy A (coreMark a j)=0) :
    (∑ j,energy A (fun v=>marked b k l j v+coreMark a j v))≤
      (∑ v,b v*(labelPrice (fun i=>row A (a i) v) (k v)+labelPrice (fun i=>row A (a i) v) (l v)))+2*energy A b := by
  classical
  have add j := R4Rounding.splitCost A tf.symmetry (marked b k l j) (coreMark a j) 1 1
  simp only [one_mul,mul_one,one_pow,free,add_zero] at add
  simp only [energy,add,sum_add_distrib] 
  have cost := mark_internal A tf b k l nd b0
  have cash := cross_price A a b k l
  unfold energy at cost
  linarith only [cost,cash]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.two_marks
#print axioms SparseHalfSuite.Deletion.mark_sum
#print axioms SparseHalfSuite.Deletion.mark_internal
#print axioms SparseHalfSuite.Deletion.cross_price
#print axioms SparseHalfSuite.Deletion.label_cost
