import Main_ColoredCubicReference
import Main_ConvexAverages
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cubic_wedge_budget (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i) (law : capacities ν)
    {x y T : ℝ} (xp : 0<x) (yp : 1/2<y) (mass : (∑ i,X i)=x) (total : x+y=1) (tp : 0<T)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36)) :
    let q:=1-1/(2*y)
    let W i:=row A X i/x
    let L:=average ν W
    let h:=x/y
    let δ:=(T-energy A X)/y^2/q-h*L
    ((1-L)*δ+h*(average ν (fun i=>(W i)^2)-L^2))/q≤163/500*q := by
  intro q W L h δ
  let π i:=X i/x
  let a i:=1-row A ν i
  let z i:=form A (neighborMass A ν i) X/y
  let P:=(T-energy A X)/y^2
  have pm : (∑ i,π i)=1:=by simp only [π,div_eq_mul_inv,←sum_mul,mass,mul_inv_cancel₀ xp.ne']
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have bills (i : I) : P*a i≤q*(form A ν X/y-z i)+163/500*q^3:=
    cubic_reference_price A tf X ν xn law yp (by linarith only [mass,total]) tp bad bi tri i
  have raw:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (bills i) (div_nonneg (xn i) xp.le : 0≤π i))
  have left (i : I) : π i*(P*a i)=P*(π i*a i):=by ring
  have right (i : I) : π i*(q*(form A ν X/y-z i)+163/500*q^3)=
      (q*(form A ν X/y)+163/500*q^3)*π i-q*(π i*z i):=by ring
  change (∑ i,π i*(P*a i))≤∑ i,π i*(q*(form A ν X/y-z i)+163/500*q^3) at raw
  simp only [left,right,sum_sub_distrib,←mul_sum,pm,mul_one] at raw
  change P*average π a≤q*(form A ν X/y)+163/500*q^3-q*average π z at raw
  obtain ⟨ma,mp,mz⟩:=convex_purchase_averages A tf.symmetry X ν (y:=y) xp mass
  rw [ma,mp,mz] at raw
  have restore : P=q*(δ+h*L):=by dsimp only [δ,P];field_simp;ring
  rw [restore] at raw
  apply (div_le_iff₀ qp).mpr
  apply le_of_mul_le_mul_left (a:=q) _ qp
  linarith only [raw]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.cubic_wedge_budget
