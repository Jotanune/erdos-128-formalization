import Main_ForestDirectCorEnclosure
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic
noncomputable section

def panelChecked (b : OuterRecord) (d : PanelParameters) : Bool:=
  decide (0<d.sLo ∧ 6*d.base.J<d.base.rlo ∧ 2*d.base.J<d.base.dmax ∧
    0<d.target ∧ d.target≤bandBottom ∧ d.costLo≤b.cost bandBottom) &&
  lower b sE d.sLo && upper b sE d.sHi && upper b sigmaE d.sigma &&
  lower b qE 0 && upper b qE d.qHi && lower b restE d.restLo &&
  lower b densityE d.densityLo && lower b rE d.base.rlo && upper b rE d.base.rhi &&
  upper b insideE d.base.Aupper && upper b degreeCostE d.base.degreeCost &&
  upper b xE d.base.xhi && upper b yE d.base.yhi &&
  lower b xyE d.base.xloylo && upper b xyE d.base.xhiyhi &&
  upper b (crossE d.costLo) d.base.cross && upper b biasPriceE d.base.price &&
  upper b degreeE d.base.dmax

theorem panel_physical (b : OuterRecord) (d : PanelParameters) {T x z i L : ℝ} (tlo : (bandBottom:ℝ)≤T)
    (xp : 0<x) (xh : x<1/2) (peak : i+x*(1-x)*L≤b.priceHi bandBottom) (cost : (b.cost bandBottom:ℝ)≤ i)
    (inside : Physical b (entries b T x z i L)) (checks : panelChecked b d=true) :
    let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
    PanelDomain d a ∧ (a.α/2)/a.y≤a.D := by
  intro a
  let u:=entries b T x z i L
  simp only [panelChecked,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at checks
  obtain ⟨ds,jr,jd,target,tar,cl,sL,sH,sg,qL,qH,rs,dd,rL,rH,iu,dc,xx,yy,xyL,xyH,cr,pr,dmax⟩:=checks
  have getLow {e : Tape} {v : ℚ} (h : lower b e v=true) : (v:ℝ)≤e.eval u:=(inside.limits b e v).2 h
  have getHigh {e : Tape} {v : ℚ} (h : upper b e v=true) : e.eval u≤(v:ℝ):=(inside.limits b e v).1 h
  obtain ⟨ii,ss,sig,_,rr,_,_⟩:=cut_fields b d.base.J d.base.bias d.base.dmax xp xh (z:=z) (i:=i) (L:=L) (T:=T)
  have ss' : sE.eval u=a.s:=ss
  have maxRest : restE.eval u=a.rest:=by
    simp only [restE,tape_max,tape_sub,tape_div,tape_const,eval1,ss']
    change max (1-((3673/10000:ℚ):ℝ)/(1-x)) ((shoreJ T x z/(1-x)^2)/a.s)=_
    unfold CutAmounts.rest;change _=max (1-(3673/10000:ℝ)/(1-x)) ((2*(shoreJ T x z/(1-x)^2)/2)/a.s)
    push_cast;ring_nf
  have minCost : (d.costLo:ℝ)≤ i := (Rat.cast_le.mpr cl).trans cost
  have crBound : a.x*a.y*a.L≤(crossE d.costLo).eval u:=by
    simp only [crossE,tape_min,tape_mul,tape_sub,tape_const]
    change x*(1-x)*L≤min (x*(1-x)*L) ((b.priceHi bandBottom:ℝ)-d.costLo)
    exact le_min le_rfl (by linarith only [peak,minCost])
  have pressure : max 0 (a.P-4*a.t)≤biasPriceE.eval u:=by
    simp only [biasPriceE,tape_max,tape_sub,tape_mul,eval0,eval4]
    exact max_le_max_left _ (sub_le_sub_right peak _)
  have size : (a.α/2)/a.y≤a.D:=by
    have est:=getHigh dmax
    simp only [degreeE,tape_div,tape_const] at est
    change ((3673/20000:ℚ):ℝ)/(1-x)≤d.base.dmax at est
    convert est using 1;norm_num [a,cutAt,markedAmounts]
  refine ⟨?_,size⟩
  refine ⟨⟨by exact_mod_cast ds,(getLow sL).trans_eq ss',ss'.symm.trans_le (getHigh sH),sig.symm.trans_le (getHigh sg),
    by simpa only [Rat.cast_zero] using getLow qL,getHigh qH,(getLow rs).trans_eq maxRest,getLow dd⟩,rfl,rfl,by exact_mod_cast jr,by exact_mod_cast jd,
    (getLow rL).trans_eq rr,rr.symm.trans_le (getHigh rH),getHigh iu,?_,getHigh xx,getHigh yy,getLow xyL,getHigh xyH,
    crBound.trans (getHigh cr),le_rfl,pressure.trans (getHigh pr),minCost.trans_eq ii.symm,by exact_mod_cast target,
    (Rat.cast_le.mpr tar).trans tlo⟩
  have est:=getHigh dc
  simp only [degreeCostE,tape_mul,tape_const] at est
  convert est using 1;norm_num [a,cutAt,markedAmounts,u]

end
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.panel_physical
