import Main_ForestDirectGeometry
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest ForestArithmetic
noncomputable section

def panelChecked (b : OuterRecord) (d : PanelParameters) : Bool:=
  let box:=baseBox b
  decide (0<d.sLo ∧ 6*d.base.J<d.base.rlo ∧ 2*d.base.J<d.base.dmax ∧
    0<d.target ∧ d.target≤bandBottom ∧ d.costLo≤b.cost bandBottom) &&
  floorCheck sE box d.sLo && sE.checkUpper box d.sHi && sigmaE.checkUpper box d.sigma &&
  floorCheck qE box 0 && qE.checkUpper box d.qHi && floorCheck restE box d.restLo &&
  floorCheck densityE box d.densityLo && floorCheck rE box d.base.rlo && rE.checkUpper box d.base.rhi &&
  insideE.checkUpper box d.base.Aupper && degreeCostE.checkUpper box d.base.degreeCost &&
  xE.checkUpper box d.base.xhi && yE.checkUpper box d.base.yhi &&
  floorCheck xyE box d.base.xloylo && xyE.checkUpper box d.base.xhiyhi &&
  (crossE d.costLo).checkUpper box d.base.cross && biasPriceE.checkUpper box d.base.price &&
  degreeE.checkUpper box d.base.dmax

theorem panel_physical (b : OuterRecord) (d : PanelParameters) {T x z i L : ℝ} (tlo : (bandBottom:ℝ)≤T)
    (xp : 0<x) (xh : x<1/2) (peak : i+x*(1-x)*L≤b.priceHi bandBottom) (cost : (b.cost bandBottom:ℝ)≤ i)
    (inside : BoxContains (baseBox b) (entries b T x z i L)) (checks : panelChecked b d=true) :
    let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
    PanelDomain d a ∧ (a.α/2)/a.y≤a.D := by
  intro a
  let u:=entries b T x z i L
  simp only [panelChecked,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at checks
  obtain ⟨ds,jr,jd,target,tar,cl,sL,sH,sg,qL,qH,rs,dd,rL,rH,iu,dc,xx,yy,xyL,xyH,cr,pr,dmax⟩:=checks
  have lower {e : Tape} {v : ℚ} (h : floorCheck e (baseBox b) v=true) : (v:ℝ)≤e.eval u:=floorCheck_sound inside h
  have upper {e : Tape} {v : ℚ} (h : e.checkUpper (baseBox b) v=true) : e.eval u≤(v:ℝ):=e.checkUpper_sound _ _ inside _ h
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
    have est:=upper dmax
    simp only [degreeE,tape_div,tape_const] at est
    change ((3673/20000:ℚ):ℝ)/(1-x)≤d.base.dmax at est
    convert est using 1;norm_num [a,cutAt,markedAmounts]
  refine ⟨?_,size⟩
  refine ⟨⟨by exact_mod_cast ds,(lower sL).trans_eq ss',ss'.symm.trans_le (upper sH),sig.symm.trans_le (upper sg),
    by simpa only [Rat.cast_zero] using lower qL,upper qH,(lower rs).trans_eq maxRest,lower dd⟩,rfl,rfl,by exact_mod_cast jr,by exact_mod_cast jd,
    (lower rL).trans_eq rr,rr.symm.trans_le (upper rH),upper iu,?_,upper xx,upper yy,lower xyL,upper xyH,
    crBound.trans (upper cr),le_rfl,pressure.trans (upper pr),minCost.trans_eq ii.symm,by exact_mod_cast target,
    (Rat.cast_le.mpr tar).trans tlo⟩
  have est:=upper dc
  simp only [degreeCostE,tape_mul,tape_const] at est
  convert est using 1;norm_num [a,cutAt,markedAmounts,u]

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.panel_physical
