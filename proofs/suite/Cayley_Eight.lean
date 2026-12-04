import Cayley_Column
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Complex Real
namespace SparseHalfSuite.Octagon
noncomputable section

/-- Fourier coefficient of four consecutive positive and four negative phases. -/
def coefficient (z : ℂ) := (1+z+z^2+z^3-z^4-z^5-z^6-z^7)/8
def cis (a : ℝ) : ℂ := ⟨Real.cos a,Real.sin a⟩

theorem geometric {z : ℂ} (h : z^4= -1) : coefficient z*(1-z)=1/2 := by
  have fact : coefficient z*(1-z)=(1-z^4)^2/8 := by unfold coefficient;ring
  rw [fact,h];norm_num

theorem chord (a : ℝ) : ‖1-cis (2*a)‖=2*|Real.sin a| := by
  have sq := Complex.sq_norm (1-cis (2*a))
  rw [Complex.normSq_apply] at sq
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,cis] at sq
  have unit := Real.sin_sq_add_cos_sq (2*a)
  have co := Real.cos_two_mul a
  have abs := sq_abs (Real.sin a)
  have targ : ‖1-cis (2*a)‖^2=(2*|Real.sin a|)^2 := by
    unfold cis
    nlinarith only [sq,unit,co,Real.sin_sq_add_cos_sq a,abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp targ

theorem fourier_modulus (a : ℝ) (oddPhase : (cis (2*a))^4= -1) :
    ‖coefficient (cis (2*a))‖=1/(4*|Real.sin a|) := by
  have h := congrArg (fun u : ℂ=>‖u‖) (geometric oddPhase)
  simp only [norm_mul,chord,norm_div,norm_one,Complex.norm_ofNat] at h
  have nz : 4*|Real.sin a|≠0 := by
    intro z
    have := (mul_eq_zero.mp z).resolve_left (by norm_num)
    rw [this] at h;norm_num at h
  apply (eq_div_iff nz).mpr
  linarith only [h]

theorem eighth_root (j : ℕ) (odd : Odd j) :
    (cis (2*((j:ℝ)*Real.pi/8)))^4= -1 := by
  have rep (a : ℝ) : cis a=Complex.exp ((a:ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [cis,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  rw [rep,←Complex.exp_nat_mul]
  have z : (4:ℂ)*(((2*((j:ℝ)*Real.pi/8):ℝ):ℂ)*Complex.I)=
                (j:ℂ)*((Real.pi:ℂ)*Complex.I) := by push_cast;ring
  change Complex.exp ((4:ℂ)*(((2*((j:ℝ)*Real.pi/8):ℝ):ℂ)*Complex.I))= -1
  rw [z,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  exact odd.neg_one_pow

theorem odd_coefficient (j : ℕ) (h : Odd j) :
    ‖coefficient (cis (2*((j:ℝ)*Real.pi/8)))‖=1/(4*|Real.sin ((j:ℝ)*Real.pi/8)|) :=
  fourier_modulus _ (eighth_root j h)

theorem conjugate_payment (a b : ℝ) :
    (2+Real.sqrt 2)/4*(a-b*Real.sqrt 2)+(2-Real.sqrt 2)/4*(a+b*Real.sqrt 2)=a-b := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith only [congrArg (fun u : ℝ=>b*u) h]
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.geometric
#print axioms SparseHalfSuite.Octagon.chord
#print axioms SparseHalfSuite.Octagon.fourier_modulus
#print axioms SparseHalfSuite.Octagon.eighth_root
#print axioms SparseHalfSuite.Octagon.odd_coefficient
#print axioms SparseHalfSuite.Octagon.conjugate_payment
