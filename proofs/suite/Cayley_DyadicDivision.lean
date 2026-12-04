import Cayley_DyadicParity
import Mathlib.Algebra.Polynomial.Eval.Degree
open Polynomial Finset
namespace SparseHalfSuite.Dyadic
noncomputable section

def modulus (h : ℕ) : ℤ[X] := X^h+1
def series (h : ℕ) : ℤ[X] := ∑ j∈range h,X^j

theorem geometric (h : ℕ) : (1-X)*series h=1-X^h := by
  induction h with
  | zero => simp [series]
  | succ k ih =>
    rw [show series (k+1)=series k+X^k by simp [series,sum_range_succ],mul_add,ih,pow_succ];ring

theorem at_one_division (p : ℤ[X]) : ∃ q : ℤ[X],p=C (p.eval 1)+(1-X)*q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp;obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,?_⟩;rw [eval_add,map_add];linear_combination hu+hv
  | monomial n a =>
    refine ⟨-C a*series n,?_⟩
    rw [eval_monomial,one_pow,mul_one,←C_mul_X_pow_eq_monomial]
    linear_combination C a*geometric n

theorem divide_once {z : ℂ} {k : ℕ} (prim : z^(2^k)= -1) (p : ℤ[X]) (root : value p z=0) :
    ∃ q u : ℤ[X],p=(1-X)*q+modulus (2^k)*u ∧ value q z=0 := by
  obtain ⟨d,hd⟩ := even_at_one prim p root
  obtain ⟨a,ha⟩ := at_one_division p
  let h := 2^k
  let q := a+C d*series h
  have two : (1-X)*series h+modulus h=2 := by rw [geometric,modulus];ring
  have eq : p=(1-X)*q+modulus h*C d := by
    rw [hd,map_add] at ha
    dsimp [q];linear_combination ha-C d*two
  refine ⟨q,C d,eq,?_⟩
  have one : z≠1 := by rintro rfl;norm_num at prim
  rw [eq] at root
  simp [value,modulus,h,prim] at root
  exact root.resolve_left (sub_ne_zero.mpr (Ne.symm one))

theorem divide_iterate {z : ℂ} {k : ℕ} (prim : z^(2^k)= -1) (p : ℤ[X]) (root : value p z=0) (n : ℕ) :
    ∃ q u : ℤ[X],p=(1-X)^n*q+modulus (2^k)*u ∧ value q z=0 := by
  induction n with
  | zero => exact ⟨p,0,by simp,root⟩
  | succ n ih =>
    obtain ⟨q,t,eq,qr⟩ := ih
    obtain ⟨f,u,split,zf⟩ := divide_once prim q qr
    refine ⟨f,(1-X)^n*u+t,?_,zf⟩
    rw [eq,split,pow_succ];ring

theorem dyadic_binomial (k : ℕ) : ∃ q : ℤ[X],(1-X)^(2^k)=modulus (2^k)+2*q := by
  induction k with
  | zero => exact ⟨-X,by simp [modulus];ring⟩
  | succ k ih =>
    obtain ⟨q,eq⟩ := ih
    let x : ℤ[X] := X^(2^k)
    refine ⟨x+2*q+2*x*q+2*q^2,?_⟩
    simp only [pow_succ (2:ℕ),pow_mul,eq,modulus]
    dsimp [x];ring

def modTwo : ℤ→+*ZMod 2 := Int.castRingHom (ZMod 2)

theorem even_coefficients {z : ℂ} {k : ℕ} (prim : z^(2^k)= -1) (p : ℤ[X]) (root : value p z=0)
    (low : p.natDegree<2^k) : ∀ i,Even (p.coeff i) := by
  letI : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  obtain ⟨q,u,eq,_⟩ := divide_iterate prim p root (2^k)
  obtain ⟨b,bin⟩ := dyadic_binomial k
  rw [bin] at eq
  have red := congrArg (Polynomial.map modTwo) eq
  have two : ((2 : ℤ[X]).map modTwo)=0 := by
    change (C (2 : ℤ)).map modTwo=0;rw [map_C,show modTwo 2=0 by decide,map_zero]
  simp only [Polynomial.map_add,Polynomial.map_mul,two,zero_mul,add_zero,←mul_add] at red
  let M := (modulus (2^k)).map modTwo
  have degree : M.natDegree=2^k := by
    dsimp [M,modulus];simp only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
    exact natDegree_X_pow_add_C (r:=(1:ZMod 2)) 
  have vanish : p.map modTwo=0 := by
    by_contra hn
    have nonM : M≠0 := by intro h;rw [h,natDegree_zero] at degree;exact (by positivity : 0<2^k).ne degree
    have right : q.map modTwo+u.map modTwo≠0 := by intro h;rw [h,mul_zero] at red;exact hn red
    have upper : (p.map modTwo).natDegree≤p.natDegree := natDegree_map_le
    rw [red,natDegree_mul nonM right,degree] at upper;omega
  intro i
  have h := congrArg (fun f : (ZMod 2)[X]=>f.coeff i) vanish
  simp [modTwo] at h
  exact (even_iff_two_dvd).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
end
end SparseHalfSuite.Dyadic
#print axioms SparseHalfSuite.Dyadic.geometric
#print axioms SparseHalfSuite.Dyadic.at_one_division
#print axioms SparseHalfSuite.Dyadic.divide_once
#print axioms SparseHalfSuite.Dyadic.divide_iterate
#print axioms SparseHalfSuite.Dyadic.dyadic_binomial
#print axioms SparseHalfSuite.Dyadic.even_coefficients
