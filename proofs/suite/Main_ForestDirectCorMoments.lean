import Main_ForestDirectCorEnclosure
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic
noncomputable section

def smoothSigma := (jE*(1-2*qE)-tE)/(yyE*qE)
def smoothAllowance := rE*smoothSigma
def smoothPositive := emax 0 (muE*deltaE)

theorem smoother_prices (u : Fin 15→ℝ) (muNon : 0≤muE.eval u):
    allowanceE.eval u≤smoothAllowance.eval u ∧ positiveE.eval u≤smoothPositive.eval u:=by
  constructor
  · simp only [allowanceE,smoothAllowance,rE,tape_mul,eval2]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) muNon)
    exact min_le_left _ _
  · simp only [positiveE,smoothPositive,tape_max,tape_mul,eval0]
    by_cases h : 0≤deltaE.eval u
    · rw [max_eq_right h,max_eq_right (mul_nonneg muNon h)]
    · rw [max_eq_left (le_of_not_ge h),mul_zero];exact le_max_left _ _

def momentFields (v : MomentWitness) (b : OuterRecord) : Bool:=
  upper b qE v.qHi && lower b leftE v.lo && lower b directionE v.linear &&
  upper b smoothAllowance v.rhs && upper b slopeE v.coeff && upper b meanE v.intercept &&
  upper b smoothPositive v.positive && lower b hE v.hLo && decide (0<v.hLo)

theorem certified_moments (b : OuterRecord) (d : PanelParameters) (v : MomentWitness) {T x z i L : ℝ} (tLo : (bandBottom:ℝ)≤T)
    (xp : 0<x) (xh : x<1/2) (ic : i≤b.ih) (edge : i+x*(1-x)*L≤b.priceHi bandBottom) (jn : 0≤shoreJ T x z)
    (inside : Physical b (entries b T x z i L)) (checks : momentFields v b=true) :
    DirectFit v.env (cutAt T x z i L d.base.J d.base.bias d.base.dmax) i := by
  let a:=cutAt T x z i L d.base.J d.base.bias d.base.dmax
  let u:=entries b T x z i L
  simp only [momentFields,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at checks
  obtain ⟨qMax,lower,price,allowed,coef,mean,positive,hlo,hp⟩:=checks
  have up {e : Tape} {v : ℚ} (h : upper b e v=true) : e.eval u≤(v:ℝ):=(inside.limits b e v).1 h
  have low {e : Tape} {v : ℚ} (h : Correlated.lower b e v=true) : (v:ℝ)≤e.eval u:=(inside.limits b e v).2 h
  obtain ⟨_,_,_,lo,_,dr,al⟩:=cut_fields b d.base.J d.base.bias d.base.dmax xp xh (z:=z) (i:=i) (L:=L) (T:=T)
  obtain ⟨slope,intc,pos⟩:=cut_prices b d.base.J d.base.bias d.base.dmax xp xh ic edge jn
  have bot : (0:ℝ)≤bandBottom:=by norm_num [bandBottom]
  have non : 0≤muE.eval u:=div_nonneg jn (sq_nonneg _)
  have alt:=smoother_prices u non
  refine ⟨by change 0<4+4*(bandBottom:ℝ);linarith,
    by change 4+4*(bandBottom:ℝ)≤4+4*T;linarith only [tLo],(low price).trans_eq dr,
    al.symm.trans_le ((alt.1).trans (up allowed)),(low lower).trans_eq lo,up qMax,
    by change 0≤4*(bandBottom:ℝ);linarith only [bot],
    by change 4*(bandBottom:ℝ)≤4*T;linarith only [tLo],slope.trans (up coef),intc.trans (up mean),
    pos.trans (alt.2.trans (up positive)),Rat.cast_pos.mpr hp,low hlo⟩

end
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.certified_moments
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.smoother_prices
