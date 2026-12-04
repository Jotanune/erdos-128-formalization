import Cayley_EqualPhases
import Cayley_Induced
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open Regular
noncomputable section

/-- An integral sum of octagonal phases has two half-integral radical
coordinates of the same parity. -/
def Lattice (z : ℂ) : Prop := ∃ a b c d : ℤ,
  2*z.re=2*a+b*Real.sqrt 2 ∧ 2*z.im=2*c+d*Real.sqrt 2 ∧ Even (b-d)

theorem vertex_lattice (i : Fin 8) : Lattice (vertex i) := by
  have twice : 2*(Real.sqrt 2/2)=Real.sqrt 2 := by ring
  have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases split with h|h|h|h|h|h|h|h <;> subst i
  · exact ⟨1,0,0,0,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,1,0,1,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,0,1,0,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,-1,0,1,by norm_num [vertex,twice],by norm_num [vertex,twice],-1,by decide⟩
  · exact ⟨-1,0,0,0,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,-1,0,-1,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,0,-1,0,by norm_num [vertex,twice],by norm_num [vertex,twice],0,by decide⟩
  · exact ⟨0,1,0,-1,by norm_num [vertex,twice],by norm_num [vertex,twice],1,by decide⟩

theorem lattice_sum {I : Type} (s : Finset I) (θ : I→Fin 8) : Lattice (∑ i∈s,vertex (θ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,0,0,0,by simp,by simp,0,by decide⟩
  | insert i s fresh ih=>
    rw [sum_insert fresh]
    obtain ⟨a,b,c,d,real,imag,k,par⟩ := vertex_lattice (θ i)
    obtain ⟨A,B,C,D,re,im,t,p⟩ := ih
    refine ⟨a+A,b+B,c+C,d+D,?_,?_,k+t,by omega⟩
    · simp only [Complex.add_re,Int.cast_add];linear_combination real+re
    · simp only [Complex.add_im,Int.cast_add];linear_combination imag+im

theorem real_lattice {z : ℂ} (real : z.im=0) (h : Lattice z) : ∃ a b : ℤ,z.re=a+b*Real.sqrt 2 := by
  obtain ⟨a,b,c,d,re,im,k,par⟩ := h
  have eq : ((2*c:ℤ):ℝ)+(d:ℝ)*Real.sqrt 2=0 := by push_cast;rw [real] at im;linarith
  obtain ⟨_,dz⟩ := QuadraticField.independent _ _ eq
  have bk : b=k+k := by omega
  rw [bk] at re;push_cast at re
  exact ⟨a,k,by linarith⟩

theorem scalar_integral {I : Type} (s : Finset I) (θ : I→Fin 8) {ev : ℝ}
    (column : (∑ i∈s,vertex (θ i))=(ev:ℂ)) : ∃ a b : ℤ,ev=a+b*Real.sqrt 2 := by
  have h := lattice_sum s θ
  rw [column] at h
  exact real_lattice (Complex.ofReal_im ev) h

/-- No factorization library is needed for the eight roots. -/
theorem one_power : (vertex 1)^4= -1 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have z : (vertex 1)^2=Complex.I := by
    apply Complex.ext <;> norm_num [vertex,pow_two,Complex.mul_re,Complex.mul_im]
    nlinarith
  rw [show (4:ℕ)=2*2 by decide,pow_mul,z,Complex.I_sq]

theorem eighth_values (z : ℂ) (root : z^8=1) : ∃ i : Fin 8,z=vertex i := by
  have prod : (z^4-1)*(z^4+1)=0 := by linear_combination root
  rcases mul_eq_zero.mp prod with one|neg
  · rcases Induced.fourth_values z (sub_eq_zero.mp one) with h|h|h|h
    · exact ⟨0,h⟩
    · refine ⟨4,h.trans ?_⟩;apply Complex.ext <;> norm_num [vertex]
    · exact ⟨2,h⟩
    · refine ⟨6,h.trans ?_⟩;apply Complex.ext <;> norm_num [vertex]
  · let r := vertex 1
    have r0 : r≠0 := by intro h;have pow := one_power;change r^4= -1 at pow;rw [h] at pow;norm_num at pow
    have u4 : (z/r)^4=1 := by rw [div_pow,show r^4= -1 from one_power,eq_neg_of_add_eq_zero_left neg];norm_num
    have recover (w : ℂ) (eq : z/r=w) : z=w*r := (div_eq_iff r0).mp eq
    rcases Induced.fourth_values _ u4 with h|h|h|h
    · exact ⟨1,by simpa using recover _ h⟩
    · refine ⟨5,(recover _ h).trans ?_⟩;apply Complex.ext <;> norm_num [r,vertex,Complex.mul_re,Complex.mul_im]
    · refine ⟨3,(recover _ h).trans ?_⟩;apply Complex.ext <;> norm_num [r,vertex,Complex.mul_re,Complex.mul_im]
    · refine ⟨7,(recover _ h).trans ?_⟩;apply Complex.ext <;> norm_num [r,vertex,Complex.mul_re,Complex.mul_im]
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.vertex_lattice
#print axioms SparseHalfSuite.Octagon.lattice_sum
#print axioms SparseHalfSuite.Octagon.real_lattice
#print axioms SparseHalfSuite.Octagon.scalar_integral
#print axioms SparseHalfSuite.Octagon.one_power
#print axioms SparseHalfSuite.Octagon.eighth_values
