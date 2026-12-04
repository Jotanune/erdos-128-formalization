import Main_ConvexCut
import Main_ColoredWedgeMoment
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section

/-- The box uses the upper residual spectrum and the lower price. Its
supporting line may be taken at any point strictly below that upper bound. -/
theorem relaxed_tangent {q B s J u q₀ B₀ s₁ k t : ℝ} (q0 : 0≤q₀) (qr : q₀≤q)
    (b0 : 0<B₀) (br : B₀≤B) (sr : s≤s₁) (u0 : 0≤u) (ur : u<s)
    (budget : q*u+B*u/(s-u)≤J) (low : k≤u) (t0 : 0≤t) (tr : t<s₁) :
    (q₀+B₀*s₁/(s₁-t)^2)*k-B₀*t^2/(s₁-t)^2≤J := by
  let a:=q₀+B₀/(s₁-u)
  have su:=sub_pos.mpr (ur.trans_le sr)
  have st:=sub_pos.mpr tr
  have ds:=sub_pos.mpr ur
  have fee : B₀/(s₁-u)≤B/(s-u):=by
    apply (div_le_div_iff₀ su ds).mpr
    exact (mul_le_mul_of_nonneg_right br ds.le).trans (mul_le_mul_of_nonneg_left (by linarith only [sr]) (b0.le.trans br))
  have tar : B₀≤(a-q₀)*(s₁-u):=by dsimp only [a];rw [add_sub_cancel_left,div_mul_cancel₀ _ su.ne']
  have upper : a*u≤J:=by
    have :=mul_le_mul_of_nonneg_right (add_le_add qr fee) u0
    exact this.trans (by linarith only [budget,show (q+B/(s-u))*u=q*u+B*u/(s-u) by ring])
  have line:=residual_tangent (q:=q₀) b0 u0 (ur.trans_le sr) tr tar
  have sp : 0<s₁:=t0.trans_lt tr
  have slope : 0≤q₀+B₀*s₁/(s₁-t)^2:=add_nonneg q0 (div_nonneg (mul_nonneg b0.le sp.le) (sq_nonneg _))
  apply (sub_le_sub_right (mul_le_mul_of_nonneg_left low slope) _).trans
  apply le_trans _ upper
  apply le_of_mul_le_mul_right (a:=(s₁-t)^2) _ (sq_pos_of_pos st)
  field_simp [st.ne'] at line ⊢
  nlinarith only [line]

variable {I : Type} [Fintype I] [DecidableEq I]
omit [DecidableEq I] in
theorem wedge_units (A : M I) (X Y : V I) (x y : ℝ) :
    let ν i:=Y i/y
    let W i:=row A X i/x
    let dw:=∑ i,Y i*row A Y i*row A X i
    let ww:=∑ i,Y i*row A X i*row A X i
    average ν (fun i=>row A ν i*(1/2-W i))=energy A ν-dw/(x*y^2) ∧
    average ν (fun i=>(W i)^2)=ww/(y*x^2) := by
  intro ν W dw ww
  have scale (i : I) : row A ν i=row A Y i/y:=by simp only [ν,row,div_eq_mul_inv,←mul_assoc,←sum_mul]
  have mixed : average ν (fun i=>row A ν i*W i)=dw/(x*y^2):=by
    change (∑ i,ν i*(row A ν i*W i))=_
    simp_rw [scale]
    simp only [dw,div_eq_mul_inv,sum_mul,ν,W,mul_inv_rev,inv_pow]
    apply sum_congr rfl;intro i _;ring
  have identity : average ν (fun i=>row A ν i*(1/2-W i))=
      energy A ν-average ν (fun i=>row A ν i*W i):=by
    change (∑ i,ν i*(row A ν i*(1/2-W i)))=(∑ i,ν i*row A ν i)/2-∑ i,ν i*(row A ν i*W i)
    simp only [div_eq_mul_inv,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  refine ⟨by rwa [mixed] at identity,?_⟩
  change (∑ i,ν i*(W i)^2)=_
  simp only [ww,sum_mul,ν,W,div_eq_mul_inv,mul_inv_rev,inv_pow]
  apply sum_congr rfl;intro i _;ring
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.relaxed_tangent
#print axioms SparseHalfSuite.ColoredCuts.wedge_units
