import Main_ForestDirectCharges
import Main_ForestDirectPanelFit
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest ForestArithmetic
noncomputable section

structure MomentWitness where
  qHi : ℚ
  lo : ℚ
  linear : ℚ
  rhs : ℚ
  upper : ℚ
  coeff : ℚ
  star : ℚ
  intercept : ℚ
  positive : ℚ
  hLo : ℚ
deriving Repr

def MomentWitness.env (v : MomentWitness) : DirectEnvelope:=
  ⟨v.qHi,v.lo,4+4*(bandBottom:ℝ),v.linear,v.rhs,v.upper,4*(bandBottom:ℝ),v.coeff,v.star,v.intercept,v.positive,v.hLo⟩

def MomentWitness.fieldsOk (v : MomentWitness) (b : OuterRecord) : Bool:=
  let box:=baseBox b
  qE.checkUpper box v.qHi && floorCheck leftE box v.lo && floorCheck directionE box v.linear &&
  allowanceE.checkUpper box v.rhs && slopeE.checkUpper box v.coeff && meanE.checkUpper box v.intercept &&
  positiveE.checkUpper box v.positive && floorCheck hE box v.hLo && decide (0<v.hLo)

theorem certified_moments (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) {T x z i L : ℝ} (tLo : (bandBottom:ℝ)≤T)
    (xp : 0<x) (xh : x<1/2) (ic : i≤b.ih) (edge : i+x*(1-x)*L≤b.priceHi bandBottom) (jn : 0≤shoreJ T x z)
    (inside : BoxContains (baseBox b) (entries b T x z i L)) (checks : v.fieldsOk b=true) :
    DirectFit v.env (cutAt T x z i L d.base.J d.base.bias d.base.dmax) i := by
  let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  let u:=entries b T x z i L
  simp only [MomentWitness.fieldsOk,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at checks
  obtain ⟨qMax,lower,price,allowed,coef,mean,positive,hlo,hp⟩:=checks
  have up {e : Tape} {v : ℚ} (h : e.checkUpper (baseBox b) v=true) : e.eval u≤(v:ℝ):=e.checkUpper_sound _ _ inside _ h
  obtain ⟨_,_,_,lo,_,dr,al⟩:=cut_fields b d.base.J d.base.bias d.base.dmax xp xh (z:=z) (i:=i) (L:=L) (T:=T)
  obtain ⟨slope,intc,pos⟩:=cut_prices b d.base.J d.base.bias d.base.dmax xp xh ic edge jn
  have bot : (0:ℝ)≤bandBottom:=by norm_num [bandBottom]
  refine ⟨by change 0<4+4*(bandBottom:ℝ);linarith,
    by change 4+4*(bandBottom:ℝ)≤4+4*T;linarith only [tLo],(floorCheck_sound inside price).trans_eq dr,
    al.symm.trans_le (up allowed),(floorCheck_sound inside lower).trans_eq lo,up qMax,
    by change 0≤4*(bandBottom:ℝ);linarith only [bot],
    by change 4*(bandBottom:ℝ)≤4*T;linarith only [tLo],slope.trans (up coef),intc.trans (up mean),
    pos.trans (up positive),Rat.cast_pos.mpr hp,floorCheck_sound inside hlo⟩

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.certified_moments
