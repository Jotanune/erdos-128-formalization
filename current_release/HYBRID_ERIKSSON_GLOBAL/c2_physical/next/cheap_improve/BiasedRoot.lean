import RootCutIdentity
import DiscountOperator
open Finset CheapCutTwoRoots
namespace CheapDiscount
variable {I : Type} [Fintype I]

noncomputable def biased (q:Law I) (d:I→ℝ) (r:ℝ) (non:∀ z,0≤d z)
    (rp:0<r) (mean:q.E d=r) : Law I where
  w z:=q.w z*d z/r
  nn z:=div_nonneg (mul_nonneg (q.nn z) (non z)) rp.le
  mass:=by simp only [div_eq_mul_inv,←sum_mul];change q.E d*r⁻¹=1;rw [mean,mul_inv_cancel₀ rp.ne']

theorem biased_E (q:Law I) (d:I→ℝ) (r:ℝ) (nn:∀ z,0≤d z)
    (rp:0<r) (mean:q.E d=r) (f:I→ℝ) :
    (biased q d r nn rp mean).E f=q.E (fun z=>d z*f z)/r := by
  unfold Law.E avg biased
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro z _;ring

theorem biased_sign (q:Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    {r:ℝ} (rp:0<r) (non:∀ z,0≤degrees q A z) (density:E2 q A=r) (b:I) :
    (biased q _ r non rp density).E (signF A b)= -defect q A b/r := by
  rw [biased_E,defect_id q A sy b,density]
  have h (z:I):degrees q A z*signF A b z=2*(degrees q A z*A b z)-degrees q A z := by dsimp [signF];ring
  have E:q.E (degrees q A)=r:=density
  rw [q.cong h,q.sub,q.scale,E];ring

/-- Adjoint transfer of the sign bias under the physical degree reweighting. -/
theorem signed_shift (q:Law I) (d:I→ℝ) (r:ℝ) (nn:∀ z,0≤d z)
    (rp:0<r) (mean:q.E d=r) (f:I→ℝ) :
    q.E f-(biased q d r nn rp mean).E f=q.E (fun z=>(1-d z/r)*f z) := by
  rw [biased_E]
  have ex (z:I) : (1-d z/r)*f z=f z-(d z*f z)*(1/r) := by ring
  rw [q.cong ex,q.sub,q.scaleR];ring

def mixedFour (p q τ:Law I) (f:I→I→I→I→ℝ) :=
  p.E (fun a=>τ.E (fun y=>p.E (fun b=>q.E (f a y b))))

theorem mixed_exchange (p q τ:Law I) (f:I→I→I→I→ℝ) :
    mixedFour p q τ f=τ.E (fun y=>q.E (fun z=>p.E (fun b=>p.E (fun a=>f a y b z)))) := by
  unfold mixedFour
  rw [p.swapE τ];apply τ.cong;intro y
  rw [p.double_swap]
  rw [←p.swapE q (fun b z=>p.E (fun a=>f a y b z))]
  apply p.cong;intro b;exact p.swapE q (fun a z=>f a y b z)

theorem mixed_cross_identity (p q τ:Law I) (A:I→I→ℝ) :
    let F:=signF A
    let M:=fun z=>p.E (fun b=>F b z)
    let θ:=backward τ F M
    mixedFour p q τ (fun a y b z=>A b z*((1+xColor F a y b*yColor F a z)/2))=
    (1+p.E (fun b=>q.E (F b)*(1-θ b))-τ.E (fun v=>q.E (fun z=>corr p.w F v z^2)))/4 := by
  intro F M θ
  let mono a y b z:=xColor F a y b*yColor F a z
  have alg (a y b z:I) : A b z*((1+mono a y b z)/2) =
      (1/4)*(1+F b z+mono a y b z+F b z*mono a y b z) := by dsimp [F,signF,mono,xColor,yColor];ring
  have fs : mixedFour p q τ (fun _ _ b z=>F b z)=p.E (fun b=>q.E (F b)) := by simp only [mixedFour,Law.const]
  have fourier : mixedFour p q τ (fun a y b z=>F b z*mono a y b z) = -τ.E (fun y=>q.E (fun z=>corr p.w F y z^2)) := by
    rw [mixed_exchange]
    have ix y z : p.E (fun b=>p.E (fun a=>F b z*mono a y b z))= -(corr p.w F y z)^2 := by
      change avg p.w (fun b=>avg p.w (fun a=>F b z*(xColor F a y b*yColor F a z)))=_
      simpa only [mul_assoc] using signed_four_cycle p.w F y z
    simp only [ix,Law.neg]
  have price : mixedFour p q τ mono= -p.E (fun b=>q.E (F b)*θ b) := by
    have h (a y b:I) : q.E (mono a y b)= -(F b y*F a y)*q.E (F a) := by
      change q.E (fun z=>-(F b y*F a y)*F a z)=_;rw [q.scale]
    have h2 (a y:I):p.E (fun b=>-(F b y*F a y)*q.E (F a))= -(q.E (F a))*(F a y*M y) := by
      have id (b:I):-(F b y*F a y)*q.E (F a)=(-(q.E (F a))*F a y)*F b y := by ring
      rw [p.cong id,p.scale]
      change _= -(q.E (F a))*(F a y*p.E (fun b=>F b y));ring
    simp only [mixedFour,h,h2,Law.scale,θ,backward]
    rw [←p.neg];apply p.cong;intro b;ring
  have cost : mixedFour p q τ (fun a y b z=>A b z*((1+mono a y b z)/2)) =
      (1/4)*(1+mixedFour p q τ (fun _ _ b z=>F b z)+mixedFour p q τ mono+
        mixedFour p q τ (fun a y b z=>F b z*mono a y b z)) := by simp only [mixedFour,alg,Law.scale,Law.add,Law.const]
  rw [cost,fs,price,fourier]
  have t (b:I):q.E (F b)*(1-θ b)=q.E (F b)-q.E (F b)*θ b := by ring
  rw [p.cong t,p.sub];ring

end CheapDiscount
#print axioms CheapDiscount.biased_sign
#print axioms CheapDiscount.mixed_cross_identity



