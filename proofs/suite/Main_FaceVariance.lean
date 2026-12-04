import Main_Complement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset R3Spectral
namespace SparseHalfSuite.FormalMedian
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def variance (U : Finset I) (w D : V I) (avg : ℝ) :=
  ∑ i∈U,w i*(D i-avg)^2

omit [DecidableEq I] in
theorem independent_form (A : M I) (U : Finset I) (h : V I) (outside : ∀ i,i∉U → h i=0)
    (ind : ∀ i∈U,∀ j∈U,A i j=0) : form A h h=0 := by
  unfold form row
  apply sum_eq_zero
  intro i _
  by_cases iu : i∈U
  · have eq j : A i j*h j=0 := by
      by_cases ju : j∈U
      · rw [ind i iu j ju,zero_mul]
      · rw [outside j ju,mul_zero]
    simp [eq]
  · simp [outside _ iu]

omit [Fintype I] [DecidableEq I] in
theorem variance_bound (U : Finset I) (w D h : V I) (avg : ℝ) (positive : ∀ i∈U,0<w i)
    (tangent : ∑ i∈U,h i=0) :
    (∑ i∈U,D i*h i)^2 ≤ (∑ i∈U,(h i)^2/w i)*variance U w D avg := by
  have shift : (∑ i∈U,(D i-avg)*h i)=∑ i∈U,D i*h i := by
    simp [sub_mul,sum_sub_distrib,←mul_sum,tangent]
  rw [←shift]
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i hi;exact div_nonneg (sq_nonneg _) (positive i hi).le
  · intro i hi;exact mul_nonneg (positive i hi).le (sq_nonneg _)
  · intro i hi;field_simp [(positive i hi).ne'];ring

omit [Fintype I] in
theorem exact_direction (U : Finset I) (w D : V I) (positive : ∀ i∈U,0<w i)
    (weight : 0<∑ i∈U,w i) :
    let avg := (∑ i∈U,w i*D i)/(∑ i∈U,w i)
    let h := fun i=>if i∈U then w i*(D i-avg) else 0
    (∑ i∈U,h i)=0 ∧ (∑ i∈U,(h i)^2/w i)=variance U w D avg ∧
    (∑ i∈U,D i*h i)=variance U w D avg := by
  dsimp only
  let avg := (∑ i∈U,w i*D i)/(∑ i∈U,w i)
  have pay : (∑ i∈U,w i*(D i-avg))=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    dsimp [avg];field_simp
  have replace (i : I) (hi : i∈U) : (if i∈U then w i*(D i-avg) else 0)=w i*(D i-avg) := if_pos hi
  refine ⟨?_,?_,?_⟩
  · exact (sum_congr rfl replace).trans pay
  · apply sum_congr rfl;intro i hi
    rw [replace _ hi]
    change (w i*(D i-avg))^2/w i=w i*(D i-avg)^2
    field_simp [(positive _ hi).ne'];ring
  · have A (i : I) (hi : i∈U) : D i*(if i∈U then w i*(D i-avg) else 0)=
        w i*(D i-avg)^2+avg*(w i*(D i-avg)) := by rw [replace _ hi];ring
    rw [sum_congr rfl A,sum_add_distrib,←mul_sum,pay,mul_zero,add_zero];rfl

end
end SparseHalfSuite.FormalMedian
#print axioms SparseHalfSuite.FormalMedian.independent_form
#print axioms SparseHalfSuite.FormalMedian.variance_bound
#print axioms SparseHalfSuite.FormalMedian.exact_direction
