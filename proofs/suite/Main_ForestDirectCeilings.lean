import Main_ForestDirectWitness
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest ForestArithmetic
noncomputable section

def MomentWitness.upperOk (v : MomentWitness) (b : OuterRecord) (d : PanelParameters) : Bool:=
  let k:=4+4*bandBottom
  decide (v.qHi≤v.upper ∨ (0≤2*k*v.upper+v.linear ∧ v.rhs≤k*v.upper^2+v.linear*v.upper)) ||
    (decide (0<d.base.dmax ∧ v.qHi≤d.base.dmax) && (rightE d.base.dmax).checkUpper (baseBox b) v.upper)

theorem certified_upper (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) {T x z i L : ℝ}
    (inside : BoxContains (baseBox b) (entries b T x z i L)) (checks : v.upperOk b d=true)
    (fit : DirectFit v.env (cutAt T x z i L d.base.J d.base.bias d.base.dmax) i)
    {n : ℝ} (physical : DirectRange (cutAt T x z i L d.base.J d.base.bias d.base.dmax) n) :
    (v.lo:ℝ)≤n ∧ n≤v.upper := by
  let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  change DirectRange a n at physical
  change DirectFit v.env a i at fit
  simp only [MomentWitness.upperOk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checks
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
    have bound:= (rightE d.base.dmax).checkUpper_sound _ _ inside _ limit
    have nn := mul_le_mul_of_nonneg_left (le_max_right 0 (1-a.r/a.D)) qnon
    refine ⟨fit.left.trans physical.1,cap.trans (nn.trans ?_)⟩
    simpa only [rightE,tape_mul,tape_max,tape_sub,tape_div,tape_const,eval0,eval1,rE,eval2] using bound

def MomentWitness.bills (v : MomentWitness) (d : PanelParameters) : Prop:=
  let k:=4*bandBottom
  let slope:=v.coeff-2*k*v.star
  let tangent:=k*v.star^2+max 0 slope*v.upper+min 0 slope*v.lo
  let positive:=v.positive+max 0 v.coeff*v.upper
  0≤d.base.J ∧ 0≤d.base.bias ∧ 0≤positive ∧ v.intercept+tangent≤v.hLo*d.base.J ∧
    4*(positive/v.hLo)+2*d.base.J≤d.base.rlo*d.base.bias

instance (v : MomentWitness) (d : PanelParameters) : Decidable (v.bills d):=by unfold MomentWitness.bills;infer_instance

theorem charges_pass (b : DirectEnvelope) (a : CutAmounts) {i : ℝ} (fit : DirectFit b a i)
    {n : ℝ} (ok : DirectRange a n) (lo : b.nLo≤n) (hi : n≤b.N) (jp : 0≤a.J)
    (jBill : b.intercept+tangentRoof b.C b.k b.tangent b.nLo b.N≤b.hLo*a.J)
    (bBill : 4*((b.positivePart+max 0 b.C*b.N)/b.hLo)+2*a.J≤a.r*a.H)
    (bPos : 0≤b.positivePart+max 0 b.C*b.N) : a.directJ i n≤a.J ∧ a.directB i n a.J≤a.r*a.H := by
  have nn:=(le_max_left 0 (a.q-a.r)).trans ok.1
  have hs:=fit.hPos.trans_le fit.scale
  have cs:=mul_le_mul_of_nonneg_right fit.coefficient nn
  have ks:=mul_le_mul_of_nonneg_right fit.kBound (sq_nonneg n)
  have tangent:=concave_tangent_roof (c:=b.C) (v:=b.tangent) fit.kPos lo hi
  constructor
  · unfold CutAmounts.directJ;apply (div_le_iff₀ hs).mpr
    linarith only [fit.mean,cs,ks,tangent,jBill,mul_le_mul_of_nonneg_right fit.scale jp]
  · unfold CutAmounts.directB
    have cm:=mul_le_mul (max_le_max_left 0 fit.coefficient) hi nn (le_max_left _ _)
    have cap':=(div_le_div₀ bPos (add_le_add fit.positive cm) fit.hPos fit.scale)
    linarith only [bBill,cap']

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.certified_upper
#print axioms SparseHalfSuite.Cuts.DirectPanels.charges_pass
