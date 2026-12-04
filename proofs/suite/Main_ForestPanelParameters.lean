import Main_ForestPanelDivision
import Main_ForestRationalPanel
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Rational endpoints shared by the residual intervals of a terminal. -/
structure PanelParameters where
  base : RationalPanel
  sLo : ℚ
  sHi : ℚ
  sigma : ℚ
  qHi : ℚ
  restLo : ℚ
  densityLo : ℚ
  costLo : ℚ
  target : ℚ

def PanelParameters.baseMean (d : PanelParameters) : ℚ :=
  min 1 (max 0 (1-2*d.densityLo+2*max 0 d.sigma/d.sLo))

def PanelParameters.tip (d : PanelParameters) (lo : ℚ) : ℚ :=
  let v := d.sigma-2*(1-d.qHi/d.restLo)*lo
  if 0≤v then v/d.sLo else v/d.sHi

def PanelParameters.mean (d : PanelParameters) (lo : ℚ) : ℚ :=
  if d.qHi<d.restLo then min d.baseMean (max 0 (1-2*d.densityLo+2*max 0 (d.tip lo))) else d.baseMean

def PanelParameters.panel (d : PanelParameters) (n k : ℕ) : RationalPanel :=
  let l := d.base.J*k/n
  {d.base with mlo := l, mhi := d.base.J*((k:ℚ)+1)/n, imbalance := d.mean l}

/-- A signed-mean interval may be discarded before either cost comparison. -/
def PanelParameters.passes (d : PanelParameters) (n k : ℕ) : Bool :=
  let b := d.panel n k
  decide (d.qHi<d.restLo ∧ d.tip b.mlo<2*d.densityLo-1) || b.terminal d.costLo d.target

structure PanelRange (d : PanelParameters) (z : CutAmounts) : Prop where
  sPos : 0<(d.sLo:ℝ)
  sMin : (d.sLo:ℝ)≤z.s
  sMax : z.s≤d.sHi
  excess : z.s-z.r≤d.sigma
  qPos : 0≤z.q
  qMax : z.q≤d.qHi
  tail : (d.restLo:ℝ)≤z.rest
  density : (d.densityLo:ℝ)≤z.L

theorem panel_base_mean (d : PanelParameters) (z : CutAmounts) (fit : PanelRange d z) {M : ℝ}
    (unit : M≤1) (plain : M≤1-2*z.L+2*max 0 ((z.s-z.r)/z.s)) : M≤(d.baseMean:ℝ) := by
  have sp := fit.sPos.trans_le fit.sMin
  have num : z.s-z.r≤max 0 (d.sigma:ℝ) := fit.excess.trans (le_max_right _ _)
  have quot := div_le_div₀ (le_max_left 0 (d.sigma:ℝ)) num fit.sPos fit.sMin
  have roof : max 0 ((z.s-z.r)/z.s)≤max 0 (d.sigma:ℝ)/d.sLo :=
    max_le (div_nonneg (le_max_left _ _) fit.sPos.le) quot
  unfold PanelParameters.baseMean
  push_cast
  apply le_min unit
  exact (show M≤1-2*(d.densityLo:ℝ)+2*max 0 (d.sigma:ℝ)/d.sLo by
    linarith only [plain,fit.density,roof,show 2*(max 0 (d.sigma:ℝ)/d.sLo)=2*max 0 (d.sigma:ℝ)/d.sLo by ring]).trans (le_max_right _ _)

theorem panel_tip_cast (d : PanelParameters) (l : ℚ) :
    ((d.tip l:ℚ):ℝ)=quotientRoof ((d.sigma:ℝ)-2*(1-(d.qHi:ℝ)/d.restLo)*l) d.sLo d.sHi := by
  unfold PanelParameters.tip quotientRoof
  dsimp only
  split
  · next nn =>
    have h : 0≤(d.sigma:ℝ)-2*(1-(d.qHi:ℝ)/d.restLo)*l := by exact_mod_cast nn
    rw [if_pos h];push_cast;rfl
  · next neg =>
    have h : ¬0≤(d.sigma:ℝ)-2*(1-(d.qHi:ℝ)/d.restLo)*l := by exact_mod_cast neg
    rw [if_neg h];push_cast;rfl

theorem panel_signed_mean (d : PanelParameters) (z : CutAmounts) (fit : PanelRange d z) {l : ℚ} {m M : ℝ}
    (nn : 0≤(l:ℝ)) (left : (l:ℝ)≤m) (unit : M≤1)
    (plain : M≤1-2*z.L+2*max 0 ((z.s-z.r)/z.s))
    (correct : z.q<z.rest → 2*z.L-1≤z.top m ∧ M≤1-2*z.L+2*max 0 (z.top m)) :
    M≤(d.mean l:ℝ) ∧ ¬(d.qHi<d.restLo ∧ d.tip l<2*d.densityLo-1) := by
  have base := panel_base_mean d z fit unit plain
  by_cases strong : d.qHi<d.restLo
  · obtain ⟨sep,roof⟩:=signed_panel_bound z nn left fit.qPos fit.qMax (Rat.cast_lt.mpr strong) fit.tail fit.sPos fit.sMin fit.sMax fit.excess
    rw [←panel_tip_cast] at roof
    obtain ⟨guard,bound⟩:=correct sep
    have roof' := max_le_max_left 0 roof
    have bound' : M≤1-2*(d.densityLo:ℝ)+2*max 0 (d.tip l:ℝ) := by linarith only [bound,roof',fit.density]
    refine ⟨?_,?_⟩
    · simp only [PanelParameters.mean,if_pos strong,Rat.cast_min,Rat.cast_max,Rat.cast_zero,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one]
      exact le_min base (bound'.trans (le_max_right _ _))
    · rintro ⟨_,bad⟩
      have impossible : (d.tip l:ℝ)<2*(d.densityLo:ℝ)-1 := by exact_mod_cast bad
      linarith only [impossible,guard,roof,fit.density]
  · exact ⟨by simpa only [PanelParameters.mean,if_neg strong] using base,fun h=>strong h.1⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.panel_base_mean
#print axioms SparseHalfSuite.Cuts.panel_tip_cast
#print axioms SparseHalfSuite.Cuts.panel_signed_mean
