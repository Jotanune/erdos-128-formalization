import Main_ColoredShoreBounds
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest

def internalFloor (b : OuterRecord):ℚ:=
  max (max b.il (1/25)) (max (chargedFloor b) (coloredThreshold+chargedFloor b-qEnvelope b.xl))
def crossDensityFloor (b : OuterRecord):ℚ:=
  max b.ll ((2*chargedFloor b/(1-b.xl)^2)/highRatio b)
def internalRoof (b : OuterRecord):ℚ:=
  min b.ih (3197/20000-(b.xl*(1-b.xl))*crossDensityFloor b)
def edgeFloor (b : OuterRecord):ℚ:=max (151/1000) (b.il+b.xl*(1-b.xl)*b.ll)
def edgeRoof (b : OuterRecord):ℚ:=min (3197/20000) (b.ih+b.xh*(1-b.xh)*b.lh)

theorem colored_cost_bounds (b : OuterRecord) {x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (start : 1/3≤(b.xl:ℝ)) (finish : (b.xh:ℝ)<1/2) (l0 : 0≤(b.ll:ℝ))
    (j0 : 0≤(chargedFloor b:ℝ)) (mass : (chargedFloor b:ℝ)≤shoreJ coloredThreshold x z)
    (low : 1/25≤ i) (shore : shoreJ coloredThreshold x z≤ i)
    (purchase : (coloredThreshold:ℝ)≤ i-shoreJ coloredThreshold x z+cutEnvelope x)
    (flip : 2*shoreJ coloredThreshold x z/(1-x)^2≤x/(1-x)*L)
    (pl : 151/1000≤ i+x*(1-x)*L) (ph : i+x*(1-x)*L≤3197/20000):
    (internalFloor b:ℝ)≤ i ∧ i≤(internalRoof b:ℝ) ∧ (crossDensityFloor b:ℝ)≤L ∧
    (b.xl*(1-b.xl)*b.ll:ℚ)≤x*(1-x)*L ∧ x*(1-x)*L≤(b.xh*(1-b.xh)*b.lh:ℚ) ∧
    (edgeFloor b:ℝ)≤ i+x*(1-x)*L ∧ i+x*(1-x)*L≤(edgeRoof b:ℝ):=by
  let j:=shoreJ coloredThreshold x z
  have x0 : (b.xl:ℝ)≤x:=(fit 0).1
  have x1 : x≤(b.xh:ℝ):=(fit 0).2
  have c0 : (b.il:ℝ)≤ i:=(fit 2).1
  have c1 : i≤(b.ih:ℝ):=(fit 2).2
  have lL : (b.ll:ℝ)≤L:=(fit 3).1
  have lU : L≤(b.lh:ℝ):=(fit 3).2
  have xl : (0:ℝ)≤b.xl:=by linarith only [start]
  have yp : 0<1-x:=by linarith only [x1,finish]
  have hi : 0<x/(1-x):=div_pos (by linarith only [x0,start]) yp
  have r:=basic_coordinate_bounds xl x0 x1 finish
  have ratio : x/(1-x)≤(highRatio b:ℝ):=by unfold highRatio;push_cast;exact r.2.2.2.2.2.2.2
  have norm : 2*(chargedFloor b:ℝ)/(1-(b.xl:ℝ))^2≤2*j/(1-x)^2:=
    div_le_div₀ (by dsimp only [j];linarith only [mass,j0]) (by dsimp only [j];linarith only [mass]) (pow_pos yp 2) r.2.1
  have Lmin : (crossDensityFloor b:ℝ)≤L:=by
    unfold crossDensityFloor;push_cast
    apply max_le lL
    apply (div_le_iff₀ (hi.trans_le ratio)).mpr
    exact (norm.trans flip).trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ratio (l0.trans lL))
  have Lmin0 : 0≤(crossDensityFloor b:ℝ):=by unfold crossDensityFloor;push_cast;exact l0.trans (le_max_left _ _)
  have xw:=mul_nonneg (xl.trans x0) yp.le
  have lowerXY:=r.2.2.1
  have upperXY:=r.2.2.2.1
  have cross :=mul_le_mul lowerXY lL l0 xw
  have cross' :=mul_le_mul upperXY lU (l0.trans lL) (xw.trans upperXY)
  have raised :=mul_le_mul lowerXY Lmin Lmin0 xw
  have env:=envelope_decreasing start x0
  refine ⟨?_,?_,Lmin,?_,?_,?_,?_⟩
  · unfold internalFloor;push_cast;rw [cast_qEnvelope]
    exact max_le (max_le c0 low) (max_le (mass.trans shore) (by linarith only [mass,purchase,env]))
  · unfold internalRoof;push_cast
    exact le_min c1 (by linarith only [ph,raised])
  · push_cast;exact cross
  · push_cast;exact cross'
  · unfold edgeFloor;push_cast
    exact max_le pl (add_le_add c0 cross)
  · unfold edgeRoof;push_cast
    exact le_min ph (add_le_add c1 cross')
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.colored_cost_bounds
