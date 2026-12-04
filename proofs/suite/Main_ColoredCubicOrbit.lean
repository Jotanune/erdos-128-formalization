import Main_ColoredCubicLabels
import Main_ColoredCubicRows
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction CubicLaw
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem unmarked_cubic_rows (E : I→I→Prop) [DecidableRel E] (S : Finset I)
    (w : V I) (hw : capacities w) (tf : R4Sphere.TF (matrixOf E)) {T : ℝ} (bad : T≤beta (matrixOf E) w)
    (pos : 0<value w S) (band : value w S≤4339/10000)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (key : (Fin 6→I)→K) (rep : K→ColourSix)
    (model : ∀ z,∃ s,observation E S z=renameSix (rep (key z)) s) (other : Bool) :
    0≤average (typeMass (sample w 6) key) (fun d=>featureMean (cubicFeature other T) (rep d)) := by
  let A:=matrixOf E
  let X:=shore w S
  let Y:=shore w Sᶜ
  let x:=value w S
  let y:=value w Sᶜ
  let Z : V I:=fun _=>0
  have full : (fun i=>X i+Z i+Y i)=w:=by simpa only [X,Y,Z,add_zero] using shore_decomposition w S
  have mx : (∑ i,X i)=x:=by simp [X,x,shore,value]
  have shoreSum (B : Finset I) : (∑ i,shore w B i)=value w B:=by simp [shore,value]
  have my : (∑ i,Y i)=y:=shoreSum Sᶜ
  have mz : (∑ i,Z i)=0:=by simp [Z]
  have total : x+y=1:=by rw [←mx,←my,←sum_add_distrib,show (fun i=>X i+Y i)=w from shore_decomposition w S,hw.2]
  have yp : 0≤y:=by linarith only [total,band,show value w S=x from rfl]
  have h:=cubic_rows A tf X Z Y (shore_nonneg hw S) (fun _=>le_rfl) (shore_nonneg hw Sᶜ)
    (full ▸ hw) mx mz my pos yp band (θ:=0) (by norm_num) bi tri (full ▸ bad)
  have fz (v : V I) : form A Z v=0:=by simp [form,Z]
  have ez : energy A Z=0:=by unfold energy R4Rounding.cost;rw [fz];norm_num
  simp only [zero_mul,sub_zero,add_zero,mul_zero,zero_add,one_mul,one_pow,ez,fz,neg_one_mul,neg_zero,zero_sub] at h
  rw [feature_transfer E S w key rep model]
  simp_rw [observed_cubic]
  rw [cubic_test_mean w hw,map_sub,member_mass,member_mass]
  cases other
  · simp only [Bool.false_eq_true,ite_false,pair_payment]
    change 0≤energy A X*y+form A X Y/2*(y-x)+163/4000*(y-x)^3-T*y
    rw [show y-x=2*(1/2-x) by linarith only [total]]
    linarith only [show (energy A X-T)*y+(1/2-x)*form A X Y+163/500*(1/2-x)^3≥0 from h.1]
  · simp only [ite_true,pair_payment]
    change 0≤energy A Y*(y-(y-x))+0*(y-x)+163/4000*(y-x)^3-T*y
    rw [show y-x=2*(1/2-x) by linarith only [total]]
    linarith only [show (energy A Y-T)*y+(1/2-x)*(-(2*energy A Y))+163/500*(1/2-x)^3≥0 from h.2]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.unmarked_cubic_rows
