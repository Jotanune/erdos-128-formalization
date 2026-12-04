import Main_DensityDirections
import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Every residual profile majorizes the same tangent, including the zero profile. -/
theorem residual_tangent {q B s f a t : ℝ} (b0 : 0<B) (f0 : 0≤f) (small : f<s)
    (room : t<s) (physical : B≤(a-q)*(s-f)) :
    (q*(s-t)^2+B*s)*f-B*t^2≤a*f*(s-t)^2 := by
  have sp := f0.trans_lt small
  have ds := sub_pos.mpr small
  have dt := sub_pos.mpr room
  have line : B*f/(s-f)≤(a-q)*f := by
    apply (div_le_iff₀ ds).mpr
    calc B*f ≤ ((a-q)*(s-f))*f := mul_le_mul_of_nonneg_right physical f0
         _ = _ := by ring
  have gap : B*s*f-B*t^2 ≤ (B*f/(s-f))*(s-t)^2 := by
    apply le_of_mul_le_mul_right (a:=s-f) (b:=B*s*f-B*t^2) (c:=B*f/(s-f)*(s-t)^2) _ ds
    rw [show B*f/(s-f)*(s-t)^2*(s-f)=B*f*(s-t)^2 by field_simp]
    nlinarith only [mul_nonneg (mul_nonneg b0.le sp.le) (sq_nonneg (f-t))]
  have z := mul_le_mul_of_nonneg_right line (sq_nonneg (s-t))
  nlinarith only [gap,z]

/-- Summing the pointwise tangents at the mean gives Jensen's bound. A lower
estimate on that mean can be substituted directly, even when it is zero. -/
theorem convex_residual_budget (π a F : V I) (law : capacities π) {B q s u : ℝ}
    (b0 : 0<B) (q0 : 0≤q) (f0 : ∀ i,0≤F i) (small : ∀ i,F i<s)
    (budget : ∀ i,B≤(a i-q)*(s-F i)) (u0 : 0≤u) (lower : u≤average π F) :
    u<s ∧ q*u+B*u/(s-u)≤average π (fun i=>a i*F i) ∧
    ∀ t,0≤t → t<s → (q*(s-t)^2+B*s)*average π F≤
       average π (fun i=>a i*F i)*(s-t)^2+B*t^2 := by
  obtain ⟨i,_,best⟩ := supported_average π F law.1 (by rw [law.2];norm_num) (average π F)
    (by rw [law.2,one_mul];rfl)
  have room := lower.trans_lt (best.trans_lt (small i))
  have sp := u0.trans_lt room
  have tangent (t : ℝ) (tr : t<s) :
      (q*(s-t)^2+B*s)*average π F≤average π (fun i=>a i*F i)*(s-t)^2+B*t^2 := by
    have pt j := residual_tangent b0 (f0 j) (small j) tr (budget j)
    let k := q*(s-t)^2+B*s
    have raw := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (pt j) (law.1 j))
    have lhs j : π j*((q*(s-t)^2+B*s)*F j-B*t^2)=k*(π j*F j)-π j*(B*t^2) := by dsimp [k];ring
    have rhs j : π j*(a j*F j*(s-t)^2)=(π j*(a j*F j))*(s-t)^2 := by ring
    simp only [lhs,rhs,sum_sub_distrib,←mul_sum,←sum_mul,law.2,one_mul] at raw
    change k*average π F-B*t^2≤average π (fun j=>a j*F j)*(s-t)^2 at raw
    change k*average π F≤_;linarith only [raw]
  refine ⟨room,?_,fun t _ tr=>tangent t tr⟩
  have hu := mul_le_mul_of_nonneg_left lower (add_nonneg (mul_nonneg q0 (sq_nonneg (s-u))) (mul_nonneg b0.le sp.le))
  have total := hu.trans (tangent u room)
  have pos := sub_pos.mpr room
  apply le_of_mul_le_mul_right (a:=(s-u)^2) _ (sq_pos_of_pos pos)
  rw [show (q*u+B*u/(s-u))*(s-u)^2=q*u*(s-u)^2+B*u*(s-u) by field_simp;ring]
  nlinarith only [total]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.residual_tangent
#print axioms SparseHalfSuite.Cuts.convex_residual_budget
