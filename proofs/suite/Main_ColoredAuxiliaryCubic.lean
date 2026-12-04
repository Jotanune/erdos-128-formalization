import Main_ColoredCubicOrbit
import Main_ColoredResidualBudget
import Main_ColoredProjectionLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- On the marked secondary shore the remaining mass includes both unmarked colours. -/
def secondaryCubic (A : M I) (S : Finset I) (T : ℝ) (other : Bool) (z : Fin 4→I) : ℝ :=
  let Z := memberPay Sᶜ
  let K := Z-memberPay S
  let B := if other then Sᶜ else S
  let p := (z 0,z 1)
  (1/2:ℝ)*pairSame A B B p*(if other then Z (z 2)-K (z 2) else Z (z 2))+
    (if other then (0:ℝ) else 1/2)*pairSame A S Sᶜ p*K (z 2)+
    (163/4000:ℝ)*K (z 0)*K (z 1)*K (z 2)-T*Z (z 2)

theorem secondary_cubic_rows (A : M I) (tf : R4Sphere.TF A) (w : V I) (hw : capacities w) (S : Finset I)
    (small : value w S≤1/2) {T : ℝ} (bad : T≤beta A w)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) (other : Bool) :
    0≤average (sample w 4) (secondaryCubic A S T other) := by
  let X:=shore w S
  let Y:=shore w Sᶜ
  let Z : V I:=fun _=>0
  let x:=value w S
  let y:=value w Sᶜ
  let t:=1/2-x
  have full : (fun i=>X i+Z i+Y i)=w:=by simpa only [X,Y,Z,add_zero] using shore_decomposition w S
  have mx : (∑ i,X i)=x:=by simp [X,x,shore,value]
  have mass (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have my : (∑ i,Y i)=y:=mass Sᶜ
  have total : x+y=1:=by rw [←mx,←my,←sum_add_distrib,show (fun i=>X i+Y i)=w from shore_decomposition w S,hw.2]
  have tp : 0≤t:=sub_nonneg.mpr small
  have yp : 0<y:=by linarith only [total,show x≤1/2 from small]
  have room : t≤y:=by dsimp only [t];linarith only [total]
  have ez : energy A Z=0:=by simp [energy,R4Rounding.cost,form,Z]
  have h:=residual_budgets A tf X Z Y (shore_nonneg hw S) (fun _=>le_rfl) (shore_nonneg hw Sᶜ)
    (full ▸ hw) my yp ⟨tp,room⟩ (show t=1/2-∑ i,X i by rw [mx]) ez bi tri (full ▸ bad)
  have joined : (fun i=>Z i+Y i)=Y:=by simp [Z]
  simp only [joined] at h
  let B:=if other then Sᶜ else S
  let F:=cubicTest other (pairSame A B B) (pairSame A S Sᶜ) (memberPay Sᶜ) (memberPay Sᶜ-memberPay S) T
  have identity (u : Fin 6→I) : F u=secondaryCubic A S T other (dropSite (dropSite u)) := by
    have idx₁ : ((1:Fin 4).castSucc).castSucc=(1:Fin 6):=rfl
    have idx₂ : ((2:Fin 4).castSucc).castSucc=(2:Fin 6):=rfl
    cases other <;> simp only [idx₁,idx₂,F,cubicTest,pairSite,secondaryCubic,dropSite,Pi.add_apply,Pi.sub_apply,
      B,Bool.false_eq_true,ite_true,ite_false,Fin.castSucc_zero] <;> ring
  have proj:=drop_last_draw w hw 5 (fun u=>secondaryCubic A S T other (dropSite u))
  rw [drop_last_draw w hw] at proj
  rw [←proj]
  change 0≤average (sample w 6) (fun u=>secondaryCubic A S T other (dropSite (dropSite u)))
  simp_rw [←identity]
  unfold F
  rw [cubic_test_mean w hw,map_sub,member_mass,member_mass]
  have diff:y-x=2*t:=by dsimp only [t];linarith only [total]
  cases other
  · simp only [Bool.false_eq_true,ite_false,pair_payment]
    change 0≤energy A X*y+form A X Y/2*(y-x)+163/4000*(y-x)^3-T*y
    rw [diff];linarith only [h.2.2.1]
  · simp only [ite_true,pair_payment]
    change 0≤energy A Y*(y-(y-x))+0*(y-x)+163/4000*(y-x)^3-T*y
    rw [diff];linarith only [h.2.2.2]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.secondary_cubic_rows
