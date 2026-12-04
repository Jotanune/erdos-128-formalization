import Main_ForestDirectCorRange
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest

/-- At the vertex or either endpoint a supporting line for the convex
quadratic bounds it below throughout the entire moment interval. -/
def obstructed (v : MomentWitness):Bool:=
  let k:=4+4*bandBottom
  let slope:=2*k*v.star+v.linear
  decide (v.rhs<k*v.star^2+v.linear*v.star+
    max 0 slope*(v.lo-v.star)+min 0 slope*(v.upper-v.star))

theorem empty_moment (v : MomentWitness) (z : CutAmounts) {c n : ℝ} (fit : DirectFit v.env z c)
    (lo : (v.lo:ℝ)≤n) (hi : n≤(v.upper:ℝ)) (range : DirectRange z n) (test : obstructed v=true) : False:=by
  let k:ℝ:=4+4*(bandBottom:ℝ)
  let a:ℝ:=v.linear
  let t:ℝ:=v.star
  let slope:=2*k*t+a
  have pos : 0<k:=fit.pos
  have non : 0≤n:=(le_max_left 0 _).trans range.1
  have cap : k*n^2+a*n≤(v.rhs:ℝ):=
    (add_le_add (mul_le_mul_of_nonneg_right fit.curvature (sq_nonneg _))
      (mul_le_mul_of_nonneg_right fit.price non)).trans (range.2.2.2.trans fit.allowance)
  have tangent : k*t^2+a*t+slope*(n-t)≤k*n^2+a*n:=by
    dsimp only [slope];nlinarith only [mul_nonneg pos.le (sq_nonneg (n-t))]
  have first : max 0 slope*((v.lo:ℝ)-t)+min 0 slope*((v.upper:ℝ)-t)≤slope*(n-t):=by
    by_cases sg : 0≤slope
    · simp [max_eq_right sg,min_eq_left sg,mul_le_mul_of_nonneg_left (sub_le_sub_right lo t) sg]
    · have h: slope≤0:=le_of_not_ge sg
      simp [max_eq_left h,min_eq_right h,mul_le_mul_of_nonpos_left (sub_le_sub_right hi t) h]
  have rational:=of_decide_eq_true test
  have strict : (v.rhs:ℝ)<k*t^2+a*t+max 0 slope*((v.lo:ℝ)-t)+min 0 slope*((v.upper:ℝ)-t):=by
    dsimp only [slope,k,t,a]
    change v.rhs < (4+4*bandBottom)*v.star^2+v.linear*v.star+
      max 0 (2*(4+4*bandBottom)*v.star+v.linear)*(v.lo-v.star)+
      min 0 (2*(4+4*bandBottom)*v.star+v.linear)*(v.upper-v.star) at rational
    exact_mod_cast rational
  linarith only [cap,tangent,first,strict]

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.empty_moment
