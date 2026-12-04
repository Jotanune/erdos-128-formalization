import Main_ForestDirectCorMoments
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic
noncomputable section

def smoothRight (degree : ℚ):=emax 0 (qE*(1-rE/(.const degree)))

def upperOk (v : MomentWitness) (b : OuterRecord) (d : PanelParameters) : Bool:=
  let k:=4+4*bandBottom
  decide (v.qHi≤v.upper ∨ (0≤2*k*v.upper+v.linear ∧ v.rhs≤k*v.upper^2+v.linear*v.upper)) ||
    (decide (0<d.base.dmax ∧ v.qHi≤d.base.dmax) && upper b (smoothRight d.base.dmax) v.upper)

theorem certified_upper (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) {T x z i L : ℝ}
    (inside : Physical b (entries b T x z i L)) (checks : upperOk v b d=true)
    (fit : DirectFit v.env (cutAt T x z i L d.base.J d.base.bias d.base.dmax) i)
    {n : ℝ} (physical : DirectRange (cutAt T x z i L d.base.J d.base.bias d.base.dmax) n) :
    (v.lo:ℝ)≤n ∧ n≤v.upper := by
  let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  change DirectRange a n at physical
  change DirectFit v.env a i at fit
  simp only [upperOk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checks
  rcases checks with terms|⟨⟨dpos,qd⟩,limit⟩
  · have cast : v.env.small:=by
      rcases terms with all|⟨l,r⟩
      · exact Or.inl (Rat.cast_le.mpr all)
      · right;constructor
        · change 0≤2*(4+4*(bandBottom:ℝ))*(v.upper:ℝ)+v.linear;exact_mod_cast l
        · change (v.rhs:ℝ)≤(4+4*(bandBottom:ℝ))*(v.upper:ℝ)^2+v.linear*v.upper;exact_mod_cast r
    exact direct_moment_enclosed _ _ _ fit cast physical
  · have qnon : 0≤a.q:=((le_max_left 0 (a.q-a.r)).trans physical.1).trans physical.2.1
    have cap:=physical.2.2.1 (fit.right.trans (Rat.cast_le.mpr qd)) (Rat.cast_pos.mpr dpos)
    have bound:=(inside.limits b (smoothRight d.base.dmax) v.upper).1 limit
    have right : a.q*(1-a.r/a.D)≤(smoothRight d.base.dmax).eval (entries b T x z i L):=by
      simp only [smoothRight,tape_max,eval0,tape_mul,tape_sub,tape_div,tape_const,eval1,rE,eval2]
      exact le_max_right _ _
    exact ⟨fit.left.trans physical.1,cap.trans (right.trans bound)⟩
end
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.certified_upper
