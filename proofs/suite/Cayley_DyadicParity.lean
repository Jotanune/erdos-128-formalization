import Cayley_Theorem
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
open Polynomial
namespace SparseHalfSuite.Dyadic
noncomputable section

def value (p : ℤ[X]) (z : ℂ) := p.eval₂ (Int.castRingHom ℂ) z

theorem poly_parity_parts (p : ℤ[X]) :
    ∃ a b : ℤ[X],(∀ z : ℂ,value p z=value a (z^2)+z*value b (z^2)) ∧ p.eval 1=a.eval 1+b.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,e,f⟩ := hp;obtain ⟨c,d,m,n⟩ := hq
    refine ⟨a+c,b+d,fun z=>?_,?_⟩
    · simp only [value,eval₂_add] at e m ⊢
      rw [e z,m z];ring
    · simp [f,n];ring
  | monomial n t =>
    rcases Nat.even_or_odd n with ⟨j,h⟩|⟨j,h⟩
    · refine ⟨monomial j t,0,fun z=>?_,by simp⟩
      simp [value,h,show j+j=2*j by omega,pow_mul]
    · refine ⟨0,monomial j t,fun z=>?_,by simp⟩
      simp [value,h,pow_succ,pow_mul];ring

theorem even_at_one {k : ℕ} {z : ℂ} (prim : z^(2^k)= -1) (p : ℤ[X]) (zero : value p z=0) :
    Even (p.eval 1) := by
  induction k generalizing z p with
  | zero =>
    simp only [pow_zero,pow_one] at prim
    subst z
    obtain ⟨a,b,e,f⟩ := poly_parity_parts p
    have e1 := e (-1)
    have atOne (q : ℤ[X]) : value q 1=(q.eval 1:ℤ) := by
      simp [value,←Polynomial.hom_eval₂]
    rw [zero] at e1
    norm_num only [neg_one_sq,atOne,neg_one_mul] at e1
    have eq : a.eval 1=b.eval 1 := by exact_mod_cast (show ((a.eval 1:ℤ):ℂ)=((b.eval 1:ℤ):ℂ) by linear_combination -e1)
    exact ⟨b.eval 1,by rw [f,eq]⟩
  | succ k ih =>
    obtain ⟨a,b,e,f⟩ := poly_parity_parts p
    have less : (z^2)^(2^k)= -1 := by rw [←pow_mul,Nat.mul_comm 2,pow_succ] at *;exact prim
    let q := a^2-X*b^2
    have relation := e z;rw [zero] at relation
    have zq : value q (z^2)=0 := by
      simp only [q,value,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X]
      change (value a (z^2))^2-z^2*(value b (z^2))^2=0
      linear_combination (z*value b (z^2)-value a (z^2))*relation
    have both := ih less q zq
    rw [f,Int.even_add]
    simpa [q,Int.even_sub,Int.even_pow] using both
end
end SparseHalfSuite.Dyadic
#print axioms SparseHalfSuite.Dyadic.poly_parity_parts
#print axioms SparseHalfSuite.Dyadic.even_at_one
