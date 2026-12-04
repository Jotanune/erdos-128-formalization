import Cayley_Column
import Mathlib.Algebra.GeomSum
open Finset
namespace SparseHalfSuite.OddTransform
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def kernel (h : ℕ) (u : K) := ∑ j∈range h,u^(2*j+1)

theorem geometric_kernel [DecidableEq K] (h : ℕ) {u : K} (unit : u^(2*h)=1) :
    kernel h u = if u=1 then (h:K) else if u= -1 then -(h:K) else 0 := by
  classical
  have factor : kernel h u=(∑ j∈range h,(u^2)^j)*u := by simp [kernel,sum_mul,pow_mul,pow_succ]
  by_cases plus : u=1
  · simp [plus,kernel]
  by_cases minus : u= -1
  · rw [factor,minus];norm_num
  have nz : u^2-1≠0 := by
    intro z
    have pq : (u-1)*(u+1)=0 := by linear_combination z
    rcases mul_eq_zero.mp pq with p|q
    · exact plus (sub_eq_zero.mp p)
    · exact minus (eq_neg_of_add_eq_zero_left q)
  have gs := geom_sum_mul (u^2) h
  rw [←pow_mul,unit,sub_self] at gs
  have vanish := (mul_eq_zero.mp gs).resolve_right nz
  simp [factor,vanish,plus,minus]

def synthesis [DecidableEq K] (h : ℕ) (alphabet : Finset K) (B : K→K) (x : K) :=
  ∑ r∈alphabet,B r*kernel h (x/r)

theorem inversion [DecidableEq K] (h : ℕ) (alphabet : Finset K) (B : K→K)
    (roots : ∀ r∈alphabet,r^(2*h)=1) (nz : ∀ r∈alphabet,r≠0)
    (negClosed : ∀ r∈alphabet,-r∈alphabet) (odd : ∀ r∈alphabet,B (-r)= -B r)
    {x : K} (hx : x∈alphabet) : synthesis h alphabet B x=2*(h:K)*B x := by
  have point r (hr : r∈alphabet) : B r*kernel h (x/r)=
      (if r=x then (h:K)*B x else 0)+(if r= -x then (h:K)*B x else 0) := by
    have unit : (x/r)^(2*h)=1 := by rw [div_pow,roots x hx,roots r hr,div_one]
    rw [geometric_kernel h unit]
    by_cases rx : r=x
    · subst r
      have neq : x≠ -x := fun eq=>nz x hx (by linear_combination eq/2)
      simp [div_self (nz x hx),neq,mul_comm]
    by_cases opposite : r= -x
    · subst r
      have ratio : x/ -x= -1 := (div_eq_iff (neg_ne_zero.mpr (nz x hx))).mpr (by ring)
      have ne : (-1:K)≠1 := by norm_num
      simp [ratio,rx,odd _ hx,mul_comm,ne]
    have nplus : x/r≠1 := fun e=>rx (by have := (div_eq_iff (nz r hr)).mp e;simpa using this.symm)
    have nminus : x/r≠ -1 := by
      intro e
      have eq := (div_eq_iff (nz r hr)).mp e
      apply opposite;linear_combination eq
    simp [rx,opposite,nplus,nminus]
  unfold synthesis
  rw [sum_congr rfl point,sum_add_distrib]
  simp [hx,negClosed _ hx];ring

/-- Rational eigenvalues are fixed by field homomorphisms; the assertion applies to
a cyclotomic automorphism sending each occupied phase to its j-th power. -/
theorem conjugate_mode {I : Type} (N : I→Finset I) (F : I→K) (eigenvalue : ℚ)
    (mode : ∀ i,(∑ k∈N i,F k)=(eigenvalue:K)*F i) (j : ℕ) (σ : K→+*K)
    (action : ∀ i,σ (F i)=F i^j) (i : I) :
    (∑ k∈N i,F k^j)=(eigenvalue:K)*F i^j := by
  have moved := congrArg σ (mode i)
  simpa only [map_sum,map_mul,map_ratCast,action] using moved

theorem odd_mode {I : Type} [DecidableEq K] (N : I→Finset I) (F : I→K) (eigenvalue : ℚ)
    (h : ℕ) (positive : 0<h) (S : Finset K) (B : K→K)
    (roots : ∀ r∈S,r^(2*h)=1) (nz : ∀ r∈S,r≠0) (negClosed : ∀ r∈S,-r∈S)
    (odd : ∀ r∈S,B (-r)= -B r) (rangeF : ∀ i,F i∈S)
    (modes : ∀ j<h,∀ i,(∑ k∈N i,F k^(2*j+1))=(eigenvalue:K)*F i^(2*j+1)) (i : I) :
    (∑ k∈N i,B (F k))=(eigenvalue:K)*B (F i) := by
  have sumMode (r : K) : (∑ k∈N i,kernel h (F k/r))=(eigenvalue:K)*kernel h (F i/r) := by
    unfold kernel
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [div_eq_mul_inv,mul_pow,←sum_mul,modes j (mem_range.mp hj) i,mul_assoc]
  have expanded : (∑ k∈N i,synthesis h S B (F k))=(eigenvalue:K)*synthesis h S B (F i) := by
    unfold synthesis
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro r _
    rw [←mul_sum,sumMode];ring
  have inv i := inversion h S B roots nz negClosed odd (rangeF i)
  simp only [inv,←mul_sum] at expanded
  have factor : (2*(h:K))*((∑ k∈N i,B (F k))-(eigenvalue:K)*B (F i))=0 := by linear_combination expanded
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (mul_ne_zero (by norm_num)
    (by exact_mod_cast positive.ne')))

end
end SparseHalfSuite.OddTransform
#print axioms SparseHalfSuite.OddTransform.geometric_kernel
#print axioms SparseHalfSuite.OddTransform.inversion
#print axioms SparseHalfSuite.OddTransform.conjugate_mode
#print axioms SparseHalfSuite.OddTransform.odd_mode
