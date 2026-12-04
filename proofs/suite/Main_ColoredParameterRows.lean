import Main_ColoredCostBounds
import Main_ForestCenteredCoordinates
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest

noncomputable def firstShore (x : ℝ):=4*(489/20000)*((1-x)^2)
noncomputable def lastShore (x : ℝ):=2/47+x*(1/2-x)/2-489/20000
noncomputable def interpolateShore (x v : ℝ):=(1-v)*firstShore x+v*lastShore x

theorem ordered_shores {x : ℝ} (low : 3/8≤x) (high : x≤4339/10000):firstShore x≤lastShore x:=by
  unfold firstShore lastShore
  nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high),high]

theorem colored_parameter_rows (b : OuterRecord) {x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (low : 3/8≤x) (high : x≤4339/10000):
    interpolateShore x b.zl≤shoreJ coloredThreshold x z ∧ shoreJ coloredThreshold x z≤ interpolateShore x b.zh:=by
  have cmp:=sub_nonneg.mpr (ordered_shores low high)
  have sm : (b.zl:ℝ)≤z:=(fit 1).1
  have lg : z≤(b.zh:ℝ):=(fit 1).2
  have eq : shoreJ coloredThreshold x z=interpolateShore x z:=by
    rw [DirectPanels.DegreeTape.right_shore_energy low (by norm_num [coloredThreshold])]
    norm_num [interpolateShore,firstShore,lastShore,coloredThreshold]
    ring
  rw [eq];unfold interpolateShore
  constructor
  · nlinarith only [mul_nonneg cmp (sub_nonneg.mpr sm)]
  · nlinarith only [mul_nonneg cmp (sub_nonneg.mpr lg)]

/-- Coefficients in the stored four-vertex flags use the ordered cross
mass 2xy. This expression gives exactly the archived signs and units. -/
theorem parameter_linear_form (x v : ℝ):
    interpolateShore x v=
      ((2/47-489/20000)*v)+(-v/4)*x^2+(v/8)*(2*x*(1-x))+
        (1-v)*(4*(489/20000))*(1-x)^2:=by
  unfold interpolateShore firstShore lastShore
  ring

end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.ordered_shores
#print axioms SparseHalfSuite.ColoredCuts.colored_parameter_rows
#print axioms SparseHalfSuite.ColoredCuts.parameter_linear_form
