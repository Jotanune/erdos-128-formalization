import Rigidity_LabelPrice
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

def missingPairs (A : M I) (a c : V I) := ∑ s,∑ t,a s*c t*(1-A s t)

theorem weighted_rectangle (A : M I) (tf : R4Sphere.TF A) (a b c : V I)
    (a0 : ∀ i,0≤a i) (b0 : ∀ i,0≤b i) (c0 : ∀ i,0≤c i)
    {m : ℝ} (degree : ∀ i,row A b i≤m) :
    (∑ v,b v*(row A a v*row A c v))≤m*missingPairs A a c := by
  let code s t := ∑ v,b v*A v s*A v t
  have bound s t : code s t≤m*(1-A s t) := by
    rcases tf.entries s t with z|one
    · simp only [z,sub_zero,mul_one]
      calc code s t ≤ ∑ v,A s v*b v := by
             apply sum_le_sum;intro v _
             rw [tf.symmetry s v]
             rcases tf.entries v s with h|h <;> rcases tf.entries v t with g|g <;> simp [h,g,b0 v]
           _ ≤ m := degree s
    · have term v : b v*A v s*A v t=0 := by
        have tri := tf.triangle v s t
        rw [one,tf.symmetry t v] at tri
        linear_combination b v*tri
      simp [code,one,term]
  have commute : (∑ v,b v*(row A a v*row A c v))=∑ s,∑ t,a s*c t*code s t := by
    simp only [row,code,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl;intro s _
    rw [sum_comm]
    apply sum_congr rfl;intro t _
    apply sum_congr rfl;intro v _;ring
  rw [commute]
  unfold missingPairs
  simp only [mul_sum]
  apply sum_le_sum;intro s _
  apply sum_le_sum;intro t _
  have h := mul_le_mul_of_nonneg_left (bound s t) (mul_nonneg (a0 s) (c0 t))
  linarith only [h,show a s*c t*(m*(1-A s t))=m*(a s*c t*(1-A s t)) by ring]

def missingCycle (A : M I) (a : Fin 5→V I) := ∑ i,missingPairs A (a i) (a (i+1))

theorem mean_holes (A : M I) (tf : R4Sphere.TF A) (a : Fin 5→V I) (b : V I)
    (a0 : ∀ k i,0≤a k i) (b0 : ∀ i,0≤b i) {m : ℝ} (degree : ∀ i,row A b i≤m) :
    (∑ v,b v*holes (fun k=>row A (a k) v))≤m*missingCycle A a := by
  unfold missingCycle holes
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun k _=>weighted_rectangle A tf (a k) b (a (k+1)) (a0 k) b0 (a0 _) degree

theorem label_budget (A : M I) (tf : R4Sphere.TF A) (a : Fin 5→V I) (b : V I)
    (a0 : ∀ k i,0≤a k i) (b0 : ∀ i,0≤b i) {m : ℝ} (degree : ∀ i,row A b i≤m) :
    ∃ k l : I→Fin 5,(∀ v,k v≠l v) ∧
      let price v := labelPrice (fun j=>row A (a j) v) (k v)+labelPrice (fun j=>row A (a j) v) (l v)
      5*(∑ v,b v*price v)^2≤16*(∑ v,b v)*m*missingCycle A a := by
  classical
  let n v j := row A (a j) v
  have choices v := two_cheapest (n v) (fun j=>(nonnegative_degree A tf (a j) (a0 j) v).1)
  choose k l nd _ _ point using choices
  refine ⟨k,l,nd,?_⟩
  let p v := labelPrice (n v) (k v)+labelPrice (n v) (l v)
  let h := ∑ v,b v
  let t := ∑ v,b v*p v
  let P := ∑ v,b v*(p v)^2
  have h0 : 0≤h := sum_nonneg (fun v _=>b0 v)
  have moments := sum_le_sum (s:=univ) (fun v _=>mul_le_mul_of_nonneg_left (point v) (b0 v))
  change (∑ v,b v*(5*(p v)^2))≤∑ v,b v*(16*holes (n v)) at moments
  have line v : b v*(5*(p v)^2)=5*(b v*(p v)^2) := by ring
  have right v : b v*(16*holes (n v))=16*(b v*holes (n v)) := by ring
  simp only [line,right,←mul_sum] at moments
  have paid := mean_holes A tf a b a0 b0 degree
  change (∑ v,b v*holes (n v))≤_ at paid
  change 5*P≤_ at moments
  have cs := sum_nonneg (s:=univ) (fun v _=>mul_nonneg (b0 v) (sq_nonneg (h*p v-t)))
  have exp v : b v*(h*p v-t)^2=h^2*(b v*(p v)^2)-(2*h*t)*(b v*p v)+t^2*b v := by ring
  simp only [exp,sum_add_distrib,sum_sub_distrib,←mul_sum] at cs
  change 0≤h^2*P-2*h*t*t+t^2*h at cs
  change 5*t^2≤16*h*m*missingCycle A a
  rcases h0.eq_or_lt with hz|pos
  · have zz v : b v=0 := le_antisymm ((single_le_sum (fun j _=>b0 j) (mem_univ v)).trans_eq hz.symm) (b0 v)
    simp [t,zz,hz.symm]
  · have cauchy : t^2≤h*P := by
      by_contra! contra
      nlinarith only [cs,mul_pos pos (sub_pos.mpr contra)]
    have budget : 5*P≤16*(m*missingCycle A a) := by linarith only [moments,paid]
    nlinarith only [cauchy,mul_le_mul_of_nonneg_left budget h0]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.weighted_rectangle
#print axioms SparseHalfSuite.Deletion.mean_holes
#print axioms SparseHalfSuite.Deletion.label_budget
