import Main_SitePurchases
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Simultaneous perturbation of two independent subcapacities.
    D has mass 1-m. All energies count edges once. -/
theorem signed_transport_half (A:M I) (sy:symm A) (w D X Y:V I) (hw:capacities w)
    (b m x y gamma : ℝ) (bad:b≤beta A w) (hm:0≤m) (small:m<1/2)
    (dm:∑ i,D i=1-m) (xm:∑ i,X i=x) (ym:∑ i,Y i=y)
    (dn:∀ i,0≤D i ∧ D i≤w i) (xbox:∀ i,0≤X i ∧ X i≤D i)
    (ybox:∀ i,0≤Y i ∧ Y i≤D i) (ex:energy A X=0) (ey:energy A Y=0)
    (g0:0≤gamma) (gx:gamma*x≤1-2*m) (gy:gamma*y≤1-2*m) :
    0≤energy A D-4*b*(1-m)^2+gamma*(y*form A D X-x*form A D Y)
          -gamma^2*x*y*form A X Y := by
  let q i:= y*X i+(-x)*Y i
  let f i:=D i+gamma*q i
  let L:=2*(1-m)
  have xp:0≤x:=xm ▸ sum_nonneg (fun i _=>(xbox i).1)
  have yp:0≤y:=ym ▸ sum_nonneg (fun i _=>(ybox i).1)
  have lp:0<L:=by dsimp [L];linarith
  have room:0≤1-2*m:=by linarith
  have box (i:I):0≤f i ∧ f i≤L*w i := by
    have Xp:=mul_nonneg (mul_nonneg g0 yp) (xbox i).1
    have Yp:=mul_nonneg (mul_nonneg g0 xp) (ybox i).1
    have Xb:=mul_le_mul gy (xbox i).2 (xbox i).1 room
    have Yb:=mul_le_mul gx (ybox i).2 (ybox i).1 room
    have left:=mul_nonneg (by linarith only [hm] : 0≤2*m) (dn i).1
    have right:=mul_le_mul_of_nonneg_left (dn i).2 lp.le
    dsimp [f,q,L] at *
    constructor <;> nlinarith only [Xp,Yp,Xb,Yb,left,right]
  have qm:∑ i,q i=0:=by simp [q,sum_add_distrib,←mul_sum,xm,ym];ring
  have fm:∑ i,f i=1-m:=by simp [f,sum_add_distrib,←mul_sum,dm,qm]
  have phys:(fun i=>L⁻¹*f i)∈halves w := by
    constructor
    · intro i
      constructor
      · exact mul_nonneg (inv_nonneg.mpr lp.le) (box i).1
      · change L⁻¹*f i ≤ w i
        calc _ ≤ L⁻¹*(L*w i) := mul_le_mul_of_nonneg_left (box i).2 (inv_nonneg.mpr lp.le)
             _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ lp.ne',one_mul]
    · rw [←mul_sum,fm];dsimp [L];field_simp;ring
  have t:=bad.trans (beta_le hw phys)
  change b≤R4Rounding.cost A (fun i=>L⁻¹*f i) at t
  rw [R4Rounding.costScale] at t
  have cut:=mul_le_mul_of_nonneg_left t (sq_nonneg L)
  have denom:L^2*(L⁻¹)^2=1:=by rw [←mul_pow,mul_inv_cancel₀ lp.ne',one_pow]
  rw [←mul_assoc,denom,one_mul] at cut
  have quad:=R4Rounding.splitCost A sy D q 1 gamma
  simp only [one_mul,one_pow,mul_one] at quad
  change energy A f=energy A D+gamma^2*energy A q+gamma*form A D q at quad
  have qq:=R4Rounding.splitCost A sy X Y y (-x)
  change energy A q=y^2*energy A X+(-x)^2*energy A Y+y*(-x)*form A X Y at qq
  have cross:=form_add_right A D X Y y (-x)
  change form A D q=y*form A D X+(-x)*form A D Y at cross
  rw [qq,ex,ey,cross] at quad
  change (2*(1-m))^2*b≤energy A f at cut
  nlinarith only [quad,cut]

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.signed_transport_half

