import Cayley_CyclotomicField
open Polynomial
namespace SparseHalfSuite.Dyadic
noncomputable section

theorem primitive_exists (k : ℕ) : ∃ z : ℂ,z^(2^k)= -1 := by
  induction k with
  | zero => exact ⟨-1,by simp⟩
  | succ k ih =>
    obtain ⟨u,eq⟩ := ih
    have non : u≠0 := by rintro rfl;rw [zero_pow (by positivity : 2^k≠0)] at eq;norm_num at eq
    let z := Complex.exp (Complex.log u/2)
    have square : z^2=u := by
      rw [pow_two];change Complex.exp _*Complex.exp _=u
      rw [←Complex.exp_add,show Complex.log u/2+Complex.log u/2=Complex.log u by ring,Complex.exp_log non]
    exact ⟨z,by rw [pow_succ,Nat.mul_comm (2^k),pow_mul,square,eq]⟩

theorem phase_power {k : ℕ} {z : ℂ} (prim : z^(2^k)= -1) (x : ℂ) (root : x^(2*2^k)=1) :
    ∃ j : ℕ,x=z^j := by
  induction k generalizing z x with
  | zero =>
    simp at prim;subst z
    have squared : x^2=1 := by simpa using root
    have zero : (x-1)*(x+1)=0 := by linear_combination squared
    rcases mul_eq_zero.mp zero with a|b
    · exact ⟨0,by rw [pow_zero];exact sub_eq_zero.mp a⟩
    · exact ⟨1,by rw [pow_one];exact eq_neg_of_add_eq_zero_left b⟩
  | succ k ih =>
    have p : (z^2)^(2^k)= -1 := by rw [←pow_mul,Nat.mul_comm 2,pow_succ] at *;exact prim
    have r : (x^2)^(2*2^k)=1 := by rw [←pow_mul];convert root using 2;rw [pow_succ];ring
    obtain ⟨j,e⟩ := ih p (x^2) r
    have sq : (x-z^j)*(x+z^j)=0 := by
      rw [←pow_mul,Nat.mul_comm 2,pow_mul] at e;linear_combination e
    rcases mul_eq_zero.mp sq with pos|neg
    · exact ⟨j,sub_eq_zero.mp pos⟩
    · exact ⟨2^(k+1)+j,by rw [pow_add,prim,neg_one_mul];exact eq_neg_of_add_eq_zero_left neg⟩

theorem odd_inverse (a k : ℕ) : ∃ b t : ℕ,(2*a+1)*b=1+2^k*t := by
  induction k with
  | zero => exact ⟨1,2*a,by simp;omega⟩
  | succ k ih =>
    obtain ⟨b,t,eq⟩ := ih
    rcases Nat.even_or_odd t with ⟨v,h⟩|⟨v,h⟩
    · exact ⟨b,v,by rw [eq,h,pow_succ];ring⟩
    · exact ⟨b+2^k,v+a+1,by rw [mul_add,eq,h,pow_succ];ring⟩

def sameField {K L : Subfield ℂ} (eq : K=L) : K≃+*L where
  toFun x := ⟨x.val,eq ▸ x.property⟩
  invFun x := ⟨x.val,eq.symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem odd_automorphism {k : ℕ} {z : ℂ} (prim : z^(2^k)= -1) (j : ℕ) :
    ∃ σ : cyclo z≃+*cyclo z,∀ n : ℕ,(σ (⟨z,generator_mem z⟩^n)).val=(z^n)^(2*j+1) := by
  let a := 2*j+1
  let u := z^a
  have other : u^(2^k)= -1 := by
    change (z^a)^_=_
    rw [←pow_mul,Nat.mul_comm,pow_mul,prim];simp [a,pow_add,pow_mul]
  have order : z^(2^(k+1))=1 := by rw [pow_succ,pow_mul,prim];norm_num
  obtain ⟨b,t,inv⟩ := odd_inverse j (k+1)
  have returnZ : u^b=z := by
    change (z^(2*j+1))^b=z
    rw [←pow_mul,inv,pow_add,pow_one,pow_mul,order,one_pow,mul_one]
  have same : cyclo u=cyclo z := le_antisymm (contains_generator u _ ((cyclo z).pow_mem (generator_mem z) a))
    (contains_generator z _ (returnZ ▸ (cyclo u).pow_mem (generator_mem u) b))
  let σ := (fieldEquiv prim other).trans (sameField same)
  refine ⟨σ,fun n=>?_⟩
  rw [map_pow]
  change ((fieldEquiv prim other ⟨z,generator_mem z⟩).val)^n=(z^n)^a
  rw [maps_generator];dsimp [u];rw [←pow_mul,←pow_mul,Nat.mul_comm]
end
end SparseHalfSuite.Dyadic
#print axioms SparseHalfSuite.Dyadic.primitive_exists
#print axioms SparseHalfSuite.Dyadic.phase_power
#print axioms SparseHalfSuite.Dyadic.odd_inverse
#print axioms SparseHalfSuite.Dyadic.odd_automorphism
