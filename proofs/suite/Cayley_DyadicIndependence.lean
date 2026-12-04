import Cayley_DyadicDivision
import Mathlib.Algebra.Polynomial.Degree.Domain
open Polynomial Finset
namespace SparseHalfSuite.Dyadic
noncomputable section

def halve (p : ℤ[X]) : ℤ[X] := ∑ j∈p.support,monomial j (p.coeff j/2)

theorem half_coeff (p : ℤ[X]) (i : ℕ) : (halve p).coeff i=p.coeff i/2 := by
  by_cases h : i∈p.support
  · simp [halve,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq,h]
  · have zero := notMem_support_iff.mp h
    simp [halve,finset_sum_coeff,coeff_monomial,Finset.sum_ite_eq,h,zero]

theorem short_relation {z : ℂ} {k : ℕ} (prim : z^(2^k)= -1) (p : ℤ[X])
    (zero : value p z=0) (short : p.natDegree<2^k) : p=0 := by
  ext i
  have descend (n : ℕ) : ∀ f : ℤ[X],(f.coeff i).natAbs≤n → f.natDegree<2^k → value f z=0 → f.coeff i=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f bound low root
      by_contra nz
      have even := even_coefficients prim f root low
      have relation t : f.coeff t=2*(halve f).coeff t := by
        obtain ⟨a,e⟩ := even t
        rw [half_coeff,e];omega
      have eq : f=C 2*halve f := by ext t;rw [coeff_C_mul,←relation]
      have non : halve f≠0 := by intro h;have r := relation i;simp [h] at r;exact nz r
      have lower : (halve f).natDegree=f.natDegree := by
        conv_rhs => rw [eq,natDegree_mul (by norm_num) non,natDegree_C,zero_add]
      have zf : value (halve f) z=0 := by
        rw [eq] at root
        simpa [value] using root
      have size := congrArg Int.natAbs (relation i)
      rw [Int.natAbs_mul] at size
      have smaller : ((halve f).coeff i).natAbs<n := by
        change (f.coeff i).natAbs=2*((halve f).coeff i).natAbs at size
        have positive := Int.natAbs_pos.mpr nz;omega
      have vanish := ih _ smaller (halve f) le_rfl (lower.trans_lt low) zf
      exact nz (by rw [relation i,vanish,mul_zero])
  simpa using descend (p.coeff i).natAbs p le_rfl short zero

theorem folded_remainder (h : ℕ) (pos : 0<h) (p : ℤ[X]) :
    ∃ r : ℤ[X],r.natDegree<h ∧ ∀ z : ℂ,z^h= -1 → value p z=value r z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,la,ea⟩ := hp;obtain ⟨b,lb,eb⟩ := hq
    refine ⟨a+b,(natDegree_add_le _ _).trans_lt (max_lt la lb),?_⟩
    intro z hz;simp only [value,eval₂_add] at ea eb ⊢;rw [ea z hz,eb z hz]
  | monomial n t =>
    let j := n%h
    let a : ℤ := t*(-1)^(n/h)
    refine ⟨monomial j a,(natDegree_monomial_le a).trans_lt (Nat.mod_lt _ pos),?_⟩
    intro z hz
    have e : z^n=z^j*(-1)^(n/h) := by
      conv_lhs => rw [←Nat.mod_add_div n h,pow_add,pow_mul,hz]
    simp [value,j,a,e];ring

theorem move_root {k : ℕ} {z u : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1)
    (p : ℤ[X]) (zero : value p z=0) : value p u=0 := by
  obtain ⟨r,low,eq⟩ := folded_remainder (2^k) (by positivity) p
  have vr := (eq z prim).symm.trans zero
  have vanish := short_relation prim r vr low
  rw [eq u other,vanish];simp [value]
end
end SparseHalfSuite.Dyadic
#print axioms SparseHalfSuite.Dyadic.half_coeff
#print axioms SparseHalfSuite.Dyadic.short_relation
#print axioms SparseHalfSuite.Dyadic.folded_remainder
#print axioms SparseHalfSuite.Dyadic.move_root
