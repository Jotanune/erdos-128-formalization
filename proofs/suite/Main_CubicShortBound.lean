import Main_CubicDegreeBounds
import Main_CubicScalar
import Main_CubicKernelCost
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem short_scalar_cost {s v u e : ℝ} (low : 13/20≤s) (high : s≤1)
    (one : -(1-s)*v≤u) (two : (2-s)*v-s*(1-s)^2≤u)
    (energy : 2*e=s+(93/157)^2*(-s^3-3*u)) : e≤163/500 := by
  have a := mul_le_mul_of_nonneg_left one (show 0≤2-s by linarith)
  have b := mul_le_mul_of_nonneg_left two (sub_nonneg.mpr high)
  have h : -s*(1-s)^3≤(3-2*s)*u := by nlinarith only [a,b]
  have gap := short_interval s low high
  have positive : 0<3-2*s := by linarith
  apply le_of_mul_le_mul_left (a:=3-2*s) _ positive
  have eq := congrArg (fun z : ℝ=>(3-2*s)*z) energy
  dsimp only at eq;unfold shortGap at gap
  nlinarith only [eq,h,gap]

theorem short_centered_cost (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    {t : ℝ} (tp : 0<t) (small : t≤32/125) (cap : ∀ i,0<a i → row A a i≤t)
    (dense : 13*t/20≤average a (row A a)) :
    let g v i := a i*(t+(93/157)*centeredKernel A a v i)
    CenteredQuota a t a g ∧ average a (fun v=>energy A (g v))≤(163/500)*t^3 := by
  intro g
  refine ⟨kernel_quota_law A tf a law small cap dense,?_⟩
  let d := row A a
  let k := average a d
  let m₂ := average a (fun i=>(d i)^2)
  let S := edgeMean A a (fun p=>d p.1*d p.2)
  let E := average a (fun v=>energy A (g v))
  let s := k/t
  let v := (m₂-k^2)/t^2
  let u := (S-k*m₂)/t^3
  have bounds := weighted_degree_bounds A tf a law cap
  have energy := kernel_cost A tf a law t (93/157)
  change 2*E=k*t^2+(93/157)^2*(-k^3-3*(S-k*m₂)) at energy
  have high : s≤1 := (div_le_one tp).mpr (average_cap a law d t cap)
  have low : 13/20≤s := (le_div_iff₀ tp).mpr (by change 13*t/20≤k at dense;linarith only [dense])
  have t3 : 0<t^3 := pow_pos tp _
  have sfix : s*t=k := div_mul_cancel₀ _ tp.ne'
  have vfix : v*t^2=m₂-k^2 := div_mul_cancel₀ _ (pow_ne_zero _ tp.ne')
  have ufix : u*t^3=S-k*m₂ := div_mul_cancel₀ _ t3.ne'
  have one : -(1-s)*v≤u := by
    apply le_of_mul_le_mul_right (a:=t^3) _ t3
    rw [ufix,show -(1-s)*v*t^3= -(t-s*t)*(v*t^2) by ring,sfix,vfix];exact bounds.1
  have two : (2-s)*v-s*(1-s)^2≤u := by
    apply le_of_mul_le_mul_right (a:=t^3) _ t3
    rw [ufix,show ((2-s)*v-s*(1-s)^2)*t^3=(2*t-s*t)*(v*t^2)-(s*t)*(t-s*t)^2 by ring,sfix,vfix]
    have b : (2*t-k)*m₂-t^2*k≤S-k*m₂ := bounds.2
    nlinarith only [b]
  have unit : 2*(E/t^3)=s+(93/157)^2*(-s^3-3*u) := by
    apply (mul_left_inj' t3.ne').mp
    calc 2*(E/t^3)*t^3=2*E := by field_simp
         _=k*t^2+(93/157)^2*(-k^3-3*(S-k*m₂)) := energy
         _=(s+(93/157)^2*(-s^3-3*u))*t^3 := by rw [←ufix,←sfix];ring
  exact (div_le_iff₀ t3).mp (short_scalar_cost low high one two unit)
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.short_scalar_cost
#print axioms SparseHalfSuite.CubicLaw.short_centered_cost
