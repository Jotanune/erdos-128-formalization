import Main_ColoredPureClamp
import Main_ForestNeighbourDomain
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest
def coloredThreshold : ℚ:=489/20000

def rawMassLow (b : OuterRecord):ℚ:=b.corner coloredThreshold/(1-b.xl)^2
def rawMassHigh (b : OuterRecord):ℚ:=jHi b coloredThreshold/(1-b.xh)^2
def highRatio (b : OuterRecord):ℚ:=b.xh/(1-b.xh)
def peakRatio (b : OuterRecord):ℚ:=
  let T:=coloredThreshold
  max (rawMassLow b) (min (rawMassHigh b) ((1+12*T)/(2*(3+16*T))))
def improve (b : OuterRecord):Bool:=
  let T:=coloredThreshold
  let v:=peakRatio b
  decide (-(3+16*T)*v^2+(1+12*T)*v-4*T<0)
def chargedFloor (b : OuterRecord):ℚ:=if improve b then
    max (b.corner coloredThreshold) (coloredThreshold/highRatio b)
  else b.corner coloredThreshold

theorem colored_shore_bounds (b : OuterRecord) {x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (start : 1/3≤(b.xl:ℝ)) (finish : (b.xh:ℝ)<1/2)
    (zl : 0≤(b.zl:ℝ)) (zh : (b.zh:ℝ)≤1)
    (paid : 4*(coloredThreshold:ℝ)*(1-x)^2≤shoreJ coloredThreshold x z)
    (pure : PureOuter coloredThreshold x z):
    (chargedFloor b:ℝ)≤shoreJ coloredThreshold x z ∧ shoreJ coloredThreshold x z≤(jHi b coloredThreshold:ℝ):=by
  let T:ℝ:=coloredThreshold
  let j:=shoreJ T x z
  have t0 : 0≤T:=by norm_num [T,coloredThreshold]
  have x0 : (b.xl:ℝ)≤x:=(fit 0).1
  have x1 : x≤(b.xh:ℝ):=(fit 0).2
  have z0 : (b.zl:ℝ)≤z:=(fit 1).1
  have z1 : z≤(b.zh:ℝ):=(fit 1).2
  have xs : 0<x:=by linarith only [x0,start]
  have ratio:=basic_coordinate_bounds (show (0:ℝ)≤b.xl by linarith only [start]) x0 x1 finish
  obtain ⟨floor,roof⟩:=shore_energy_enclosure t0 start x0 x1 finish.le (zl.trans z0) z0 z1 (z1.trans zh)
  have lower : (b.corner coloredThreshold:ℝ)≤j:=by rw [record_corner_cast];exact floor
  have upper : j≤(jHi b coloredThreshold:ℝ):=by rw [jHi_cast];exact roof
  refine ⟨?_,upper⟩
  unfold chargedFloor
  split_ifs with check
  · rw [Rat.cast_max,Rat.cast_div];apply max_le lower
    have j0 : 0≤j:=(mul_nonneg (by linarith only [t0] : 0≤4*T) (sq_nonneg _)).trans paid
    have y0 : 0<1-x:=by linarith only [x1,finish]
    have yh : 0<1-(b.xh:ℝ):=by linarith only [finish]
    have μl : (rawMassLow b:ℝ)≤j/(1-x)^2:=by
      unfold rawMassLow;push_cast
      exact div_le_div₀ j0 lower (pow_pos y0 2) ratio.2.1
    have μu : j/(1-x)^2≤(rawMassHigh b:ℝ):=by
      unfold rawMassHigh;push_cast
      exact div_le_div₀ (j0.trans upper) upper (pow_pos yh 2) ratio.1
    have price : x/(1-x)≤(highRatio b:ℝ):=by
      unfold highRatio;push_cast;exact ratio.2.2.2.2.2.2.2
    apply improved_shore_floor t0 xs (x1.trans_lt finish) μl μu price pure
    have h: -(3+16*coloredThreshold)*(peakRatio b)^2+(1+12*coloredThreshold)*(peakRatio b)-4*coloredThreshold<0:=
      of_decide_eq_true check
    have real : ((-(3+16*coloredThreshold)*(peakRatio b)^2+(1+12*coloredThreshold)*(peakRatio b)-4*coloredThreshold:ℚ):ℝ)<((0:ℚ):ℝ):=Rat.cast_lt.mpr h
    simpa only [peakRatio,quadraticPeak,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,
      Rat.cast_neg,Rat.cast_pow,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_max,Rat.cast_min,Rat.cast_div,T] using real
  · exact lower
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.colored_shore_bounds
