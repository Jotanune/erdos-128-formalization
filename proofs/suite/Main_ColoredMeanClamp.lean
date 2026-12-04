import Main_ConvexAverages
import Main_ColoredMeanDegrees
import Main_ForestPanelDivision
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The same random reference gives the signed mean restriction used to
truncate the fourth coordinate of the rational box. -/
theorem physical_mean_clamp (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (xn : ∀ i,0≤X i) (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mass : ∑ i,X i=x) (total : x+y=1) (tp : 0<T)
    (bad : T≤beta A (fun i=>X i+y*ν i)):
    let q:=1-1/(2*y)
    let μ:=energy A ν
    let s:=(μ-T/y^2)/q
    let L:=average ν (fun i=>row A X i/x)
    s*(2*L-1)≤s-2*μ:=by
  intro q μ s L
  let π i:=X i/x
  let a i:=1-row A ν i
  have pm : ∑ i,π i=1:=by simp only [π,div_eq_mul_inv,←sum_mul,mass,mul_inv_cancel₀ xp.ne']
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have sq : s*q=μ-T/y^2:=div_mul_cancel₀ _ qp.ne'
  have price (i : I) : μ≤s*a i:=by
    let F:=energy A (fun j=>ν j-neighborMass A ν i j)/a i
    have bill:=convex_purchase_pair A tf X ν xn law yp (by linarith only [mass,total]) tp bad i
    change q<a i ∧ 0≤F ∧ F<s ∧ T/y^2≤(a i-q)*(s-F) ∧ _ at bill
    nlinarith only [sq,bill.2.2.2.1,mul_nonneg (sub_nonneg.mpr bill.1.le) bill.2.1]
  have pay:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (price i) (div_nonneg (xn i) xp.le : 0≤π i))
  have terms (i : I) : π i*(s*a i)=s*(π i*a i):=by ring
  change (∑ i,π i*μ)≤∑ i,π i*(s*a i) at pay
  simp only [terms,←sum_mul,pm,one_mul,←mul_sum] at pay
  change μ≤s*average π a at pay
  have avg:=(convex_purchase_averages A tf.symmetry X ν (y:=y) xp mass).1
  change average π a=1-L at avg
  rw [avg] at pay
  linarith only [pay]

theorem fourth_coordinate_roof {x y i L r h s α yMin xyMin hMin rMin iMin sMin sMax sig raw : ℝ}
    (rawBound : L≤raw) (L0 : 0≤L) (y0 : 0<yMin) (ylo : yMin≤y) (apos : 0≤α)
    (xy0 : 0<xyMin) (xy : xyMin≤x*y) (h0 : 0<hMin) (hl : hMin≤h)
    (rl : rMin≤r) (il : iMin≤ i) (p : i+x*y*L≤3197/20000) (deg : r+h*L≤α/y)
    (slo : sMin≤s) (shi : s≤sMax) (sigHi : s-r≤sig) (skew : s*(2*L-1)≤s-r):
    L≤min (min (min raw ((3197/20000-iMin)/xyMin)) ((α/yMin-rMin)/hMin))
      (if 0<sMin then (1+quotientRoof sig sMin sMax)/2 else raw):=by
  refine le_min (le_min (le_min rawBound ?_) ?_) ?_
  · apply (le_div_iff₀ xy0).mpr
    linarith only [p,il,mul_le_mul_of_nonneg_right xy L0]
  · have ay:=div_le_div_of_nonneg_left apos y0 ylo
    apply (le_div_iff₀ h0).mpr
    linarith only [deg,rl,ay,mul_le_mul_of_nonneg_right hl L0]
  · split
    · next active =>
      have q:=quotient_roof sigHi active slo shi
      have bound:2*L-1≤(s-r)/s:=(le_div_iff₀ (active.trans_le slo)).mpr (by simpa only [mul_comm] using skew)
      linarith only [bound,q]
    · exact rawBound

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.physical_mean_clamp
#print axioms SparseHalfSuite.ColoredCuts.fourth_coordinate_roof
