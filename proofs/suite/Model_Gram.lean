import Finite_Half_Check
open Finset R3Spectral
namespace SparseHalfSuite.FiniteCheck
noncomputable section
def intRow {n : ℕ} (a : Fin n→Fin n→Bool) (i j : Fin n) : ℤ := if a i j then 1 else 0
theorem cast_entry {n : ℕ} (a : Fin n→Fin n→Bool) (i j : Fin n) :
    ((intRow a i j : ℤ):ℝ)=realMatrix a i j := by
  by_cases h : a i j <;> simp [h,intRow,realMatrix]

theorem gram_shift {n : ℕ} (a : Fin n→Fin n→Bool) (k : Fin n→Fin n→ℤ)
    (shift scale bias : ℤ) (p : 0<scale) (b : 0≤bias)
    (entries : ∀ i j, scale*(intRow a i j+if i=j then shift else 0)=
      (∑ l,k l i*k l j)+bias) : PSD (diagShift (realMatrix a) (fun _=>-(shift:ℝ))) := by
  classical
  intro x
  have en (i j) : (scale:ℝ)*diagShift (realMatrix a) (fun _=>-(shift:ℝ)) i j =
      (∑ l,(k l i:ℝ)*(k l j:ℝ))+(bias:ℝ) := by
    have tmp := congrArg (fun z : ℤ => (z:ℝ)) (entries i j)
    push_cast at tmp
    rw [cast_entry] at tmp
    by_cases h : i=j <;> simpa [diagShift,h,sub_neg_eq_add] using tmp
  let val : V (Fin n) := fun l=>∑ i,(k l i:ℝ)*x i
  have sq : (∑ l,(val l)^2) = ∑ i,∑ j, x i*((∑ l,(k l i:ℝ)*(k l j:ℝ))*x j) := by
    simp only [val,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring
  have relation : (scale:ℝ)*form (diagShift (realMatrix a) (fun _=>-(shift:ℝ))) x x =
      (∑ l,(val l)^2)+(bias:ℝ)*(∑ i,x i)^2 := by
    rw [sq]
    simp only [form,row,pow_two,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [←Finset.mul_sum,←Finset.sum_mul]
    linarith only [congrArg (fun r : ℝ=>x i*r*x j) (en i j)]
  have bp : (0:ℝ)≤bias := by exact_mod_cast b
  have sp : (0:ℝ)<scale := by exact_mod_cast p
  apply nonneg_of_mul_nonneg_right _ sp
  rw [relation]
  exact add_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (mul_nonneg bp (sq_nonneg _))

theorem real_row_of_int {n : ℕ} (a : Fin n→Fin n→Bool) (z : Fin n→ℤ) (ev : ℤ)
    (eq : ∀ i,(∑ j,intRow a i j*z j)=ev*z i) (i : Fin n) :
    row (realMatrix a) (fun j=>(z j:ℝ)) i = (ev:ℝ)*(z i:ℝ) := by
  have h := congrArg (fun t : ℤ=>(t:ℝ)) (eq i)
  push_cast at h
  simpa only [row,cast_entry] using h
end
end SparseHalfSuite.FiniteCheck
#print axioms SparseHalfSuite.FiniteCheck.cast_entry
#print axioms SparseHalfSuite.FiniteCheck.gram_shift
#print axioms SparseHalfSuite.FiniteCheck.real_row_of_int
