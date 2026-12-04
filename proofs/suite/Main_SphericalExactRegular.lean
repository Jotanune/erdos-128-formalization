import Model_Gram
import Main_SphericalHalf
import Cayley_Bisection
open Finset R3Spectral
namespace SparseHalfSuite.SphericalExact
open Regular FiniteCheck SphericalHalf
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] in
theorem gram_lower {A : M I} (K : I→I→ℝ) {s b t : ℝ} (pos : 0<s) (bias : 0≤b)
    (entries : ∀ i j,s*(A i j+if i=j then t else 0)=(∑ l,K l i*K l j)+b)
    {X : M I} (ok : X∈corr) : -(t*orderR I)≤dotCost A X := by
  have P:=sum_nonneg (s:=univ) (fun l _=>ok.2.2 (K l))
  have C:=mul_nonneg bias (ok.2.2 (fun _=>1))
  have eq : s*(dotCost A X+t*orderR I)=(∑ l,form X (K l) (K l))+b*form X (fun _=>1) (fun _=>1) := by
    have d : (∑ i:I,∑ j:I,(if i=j then t else 0)*X i j)=t*orderR I := by
      simp [ite_mul,ok.2.1,orderR,mul_comm]
    unfold dotCost;rw [←d,←sum_add_distrib,Finset.mul_sum]
    simp_rw [←sum_add_distrib,Finset.mul_sum,←add_mul,←mul_assoc,entries,add_mul,Finset.sum_add_distrib]
    congr 1
    · simp only [form,row,Finset.sum_mul,Finset.mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl;intro i _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro l _;ring
    · simp only [form,row,one_mul,mul_one,Finset.mul_sum]
  have nn : 0≤s*(dotCost A X+t*orderR I) := eq ▸ add_nonneg P C
  linarith only [nonneg_of_mul_nonneg_right nn pos]

omit [DecidableEq I] in
theorem uniform_bill (A : M I) (d : ℝ) (rows : ∀ i,row A (fun _=>1) i=d) (X : M I) :
    gramCost A (uniform I) X=(d*orderR I+dotCost A X)/(2*(orderR I)^2) := by
  let n:=orderR I
  have np : 0<n := by dsimp [n];exact_mod_cast Fintype.card_pos
  have degree i : (∑ j,A i j)=d := by simpa [row] using rows i
  have edge : (∑ i:I,∑ j,A i j)=n*d := by simp [degree,n,orderR,nsmul_eq_mul]
  have simplex : form A (uniform I) (uniform I)=(1/n)^2*(∑ i:I,∑ j,A i j) := by
    simp only [form,row,uniform,n];simp_rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have scale : dotCost (fun i j=>uniform I i*A i j*uniform I j) X=(1/n)^2*dotCost A X := by
    simp only [dotCost,uniform,n];simp_rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  unfold gramCost;rw [simplex,scale,edge]
  change ((1/n)^2*(n*d)+(1/n)^2*dotCost A X)/2=_
  change _=(d*n+dotCost A X)/(2*n^2)
  field_simp;ring

theorem regular_values {A : M I} (sym : symm A) {d t : ℝ} (d0 : 0≤d) (tpos : 0<t)
    (rows : ∀ i,row A (fun _=>1) i=d)
    (ps : PSD (diagShift A (fun _=> -t))) (z : V I) (zz : ∀ i,z i=1 ∨ z i= -1)
    (eig : ∀ i,row A z i=(-t)*z i) (K : I→I→ℝ) {s b : ℝ} (pos : 0<s) (bias : 0≤b)
    (entries : ∀ i j,s*(A i j+if i=j then t else 0)=(∑ l,K l i*K l j)+b) :
    beta A (uniform I)=(d-t)/(8*orderR I) ∧ R4Sphere.sphereValue A (uniform I)=(d-t)/(2*orderR I) := by
  have npos : 0<orderR I := by exact_mod_cast Fintype.card_pos (α:=I)
  have pay := (bisection sym d0 (neg_lt_zero.mpr tpos) rows ps).2.mpr ⟨z,zz,eig⟩
  have sq i : (z i)^2=1 := by rcases zz i with v|v <;> rw [v] <;> norm_num
  have box i : -1≤z i ∧ z i≤1 := by rcases zz i with v|v <;> rw [v] <;> norm_num
  have pair : dotCost A (completion z)=form A z z := by
    simp only [dotCost,completion,sq,sub_self,ite_self,add_zero,form,row,Finset.mul_sum]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have fx : form A z z= -(t*orderR I) := by
    simp only [form,eig,show ∀ i,z i*(-t*z i)= -t by intro i;rcases zz i with g|g <;> rw [g] <;> ring]
    simp [orderR,nsmul_eq_mul];ring
  have minX : IsMinOn (gramCost A (uniform I)) corr (completion z) := by
    intro X hx
    change gramCost A (uniform I) (completion z)≤gramCost A (uniform I) X
    rw [uniform_bill A d rows,uniform_bill A d rows,pair,fx]
    exact div_le_div_of_nonneg_right (add_le_add_left (gram_lower K pos bias entries hx) _) (by positivity)
  refine ⟨by simpa [sub_eq_add_neg] using pay,?_⟩
  rw [R4Sphere.valueAtMin A _ (private_corr box) minX,uniform_bill A d rows,pair,fx]
  field_simp;ring
end
end SparseHalfSuite.SphericalExact
#print axioms SparseHalfSuite.SphericalExact.gram_lower
#print axioms SparseHalfSuite.SphericalExact.uniform_bill
#print axioms SparseHalfSuite.SphericalExact.regular_values
