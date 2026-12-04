import Main_ColoredFrozenContext
import Main_ColoredBatch
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum MaskCode PentagonGluing DegreeReduction CubicLaw PathStructure Forest
variable {I:Type} [Fintype I] [DecidableEq I]

def gateRegion (b:WindowBox):OuterRecord:=
  let rat (a:NonnegRatio):ℚ:=(a.num:ℚ)/(a.den:ℚ)
  ⟨rat b.x.1,rat b.x.2,rat b.z.1,rat b.z.2,rat b.i.1,rat b.i.2,rat b.l.1,rat b.l.2⟩

theorem gate_region_mem (b:WindowBox) {u:Fin 4→ℝ} (p:inWindow u b):InBox u (gateRegion b).box:=by
  obtain ⟨hx,hz,hi,hl⟩:=p
  intro k;fin_cases k
  · change (((b.x.1.num:ℚ)/(b.x.1.den:ℚ):ℚ):ℝ)≤u 0 ∧ u 0≤(((b.x.2.num:ℚ)/(b.x.2.den:ℚ):ℚ):ℝ)
    simpa only [inRange,NonnegRatio.value,Rat.cast_div,Rat.cast_natCast] using hx
  · change (((b.z.1.num:ℚ)/(b.z.1.den:ℚ):ℚ):ℝ)≤u 1 ∧ u 1≤(((b.z.2.num:ℚ)/(b.z.2.den:ℚ):ℚ):ℝ)
    simpa only [inRange,NonnegRatio.value,Rat.cast_div,Rat.cast_natCast] using hz
  · change (((b.i.1.num:ℚ)/(b.i.1.den:ℚ):ℚ):ℝ)≤u 2 ∧ u 2≤(((b.i.2.num:ℚ)/(b.i.2.den:ℚ):ℚ):ℝ)
    simpa only [inRange,NonnegRatio.value,Rat.cast_div,Rat.cast_natCast] using hi
  · change (((b.l.1.num:ℚ)/(b.l.1.den:ℚ):ℚ):ℝ)≤u 3 ∧ u 3≤(((b.l.2.num:ℚ)/(b.l.2.den:ℚ):ℚ):ℝ)
    simpa only [inRange,NonnegRatio.value,Rat.cast_div,Rat.cast_natCast] using hl

/-- Hypotheses of the retained regional calculation, independent of the leaf and its dual. -/
structure FrontierPoint (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:V I) (x z L:ℝ):Prop where
  symmetry:Symmetric E
  loopless:Irreflexive E
  triangleFree:PathStructure.TriangleFree E
  probability:capacities w
  positive:∀ v,0<w v
  extremal:∀ p,capacities p→beta (matrixOf E) p≤beta (matrixOf E) w
  minimum:∀ R,insideCost (matrixOf E) w S≤ insideCost (matrixOf E) w R
  bad:489/20000≤beta (matrixOf E) w
  degreeCap:∀ v,row (matrixOf E) w v≤919/2500
  bisection:DiscreteParts 2 (1/16)
  trisection:DiscreteParts 3 (1/36)
  bcl:DensityCut (Set.Iio (2486/10000)) (1/25)
  mass:value w S=x
  right:energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z
  cross:form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L
  xHigh:x≤4339/10000
  iLow:411/10000≤ insideCost (matrixOf E) w S
  floor:4*(coloredThreshold:ℝ)*(1-x)^2≤shoreJ coloredThreshold x z
  pure:PureOuter coloredThreshold x z
  shore:shoreJ coloredThreshold x z≤ insideCost (matrixOf E) w S
  purchase:(coloredThreshold:ℝ)≤ insideCost (matrixOf E) w S-shoreJ coloredThreshold x z+cutEnvelope x
  flip:2*shoreJ coloredThreshold x z/(1-x)^2≤x/(1-x)*L
  edgeLow:151/1000≤ insideCost (matrixOf E) w S+x*(1-x)*L
  edgeHigh:insideCost (matrixOf E) w S+x*(1-x)*L≤3197/20000
  affine:2/47≤ insideCost (matrixOf E) w S+3/20*(insideCost (matrixOf E) w S+x*(1-x)*L-151/1000)

theorem FrontierPoint.attach {E:I→I→Prop} [DecidableRel E] {S:Finset I} {w:V I} {x z L:ℝ}
    (h:FrontierPoint E S w x z L) (i:Fin 17) {parent:WindowBox}
    (same:gateRegion parent=originalRegions i)
    (box:inWindow (coord4 x z (insideCost (matrixOf E) w S) L) parent)
    (branch:(assignedBranch i).holds (value w (majorityMark (matrixOf E) w S)) (1/2-value w S)):
    CutInstance i E S w x z L:=by
  have membership:=gate_region_mem parent box
  rw [same] at membership
  have lo:1/25≤ insideCost (matrixOf E) w S:=by linarith only [h.iLow]
  exact ⟨h.symmetry,h.loopless,h.triangleFree,h.probability,h.positive,h.extremal,h.minimum,h.bad,h.degreeCap,
    h.bisection,h.trisection,h.bcl,h.mass,h.right,h.cross,h.xHigh,h.iLow,
    ⟨membership,h.floor,h.pure,lo,h.shore,h.purchase,h.flip,h.edgeLow,h.edgeHigh,h.affine⟩,branch⟩
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.gate_region_mem
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.FrontierPoint.attach
