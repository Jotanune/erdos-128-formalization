import Main_ColoredOriginalRegions
import Main_ColoredCanonicalAssignment
import Main_ColoredWedgesOnLaw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum MaskCode PentagonGluing DegreeReduction CubicLaw PathStructure Forest
noncomputable section
variable {I:Type} [Fintype I] [DecidableEq I]

/-- These are the physical hypotheses on the original R3 cell. Clipping of
the mass and the internal density is stated separately and checked against
the original rational endpoints. -/
structure CutInstance (idx:Fin 17) (E:I→I→Prop) [DecidableRel E] (S:Finset I) (w:V I) (x z L:ℝ):Prop where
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
  domain:PriceDomain (originalRegions idx) x z (insideCost (matrixOf E) w S) L
  branch:(assignedBranch idx).holds (value w (majorityMark (matrixOf E) w S)) (1/2-value w S)

variable {idx:Fin 17} {E:I→I→Prop} [DecidableRel E] {S:Finset I} {w:V I} {x z L:ℝ}
theorem CutInstance.clipped (h:CutInstance idx E S w x z L):
    PriceDomain (archiveCutPrice idx).region x z (insideCost (matrixOf E) w S) L:=
  ⟨original_box_contains idx h.domain.membership h.xHigh h.iLow,h.domain.floor,h.domain.pure,
    h.domain.low,h.domain.shore,h.domain.purchase,h.domain.flip,h.domain.edgeLow,h.domain.edgeHigh,h.domain.affine⟩

theorem CutInstance.mass_bounds (h:CutInstance idx E S w x z L):0<x ∧ x<1/2 ∧ value w Sᶜ=1-x:=by
  let r:=archiveCutPrice idx
  have check:= (low_shore_certificates idx).1
  simp only [CutPrices.check,decide_eq_true_eq] at check
  have e:((3/8:ℚ):ℝ)≤(r.region.xl:ℝ):=Rat.cast_le.mpr check.1
  have lower:(r.region.xl:ℝ)≤x:=(h.clipped.membership 0).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at e
  have total:=congrArg (fun v:I→ℝ=>∑ j,v j) (shore_decomposition w S)
  change (∑ j,(shore w S j+shore w Sᶜ j))=∑ j,w j at total
  have mass (B:Finset I):(∑ j,shore w B j)=value w B:=by simp [shore,value]
  simp only [sum_add_distrib,mass,h.probability.2,h.mass] at total
  exact ⟨by linarith only [e,lower],by linarith only [h.xHigh],by linarith only [total]⟩

theorem CutInstance.ordinary (h:CutInstance idx E S w x z L) (k:PlainPrice) (s p e:Bool):
    0≤average (typeMass (sample w 6) (archive.owner ∘ drawType E S w))
      (fun d=>featureMean (k.field s p e (489/20000) (919/2500)) (archive.plain d)):=by
  apply plain_feature_prices E S w h.probability h.symmetry h.loopless h.triangleFree h.extremal h.positive
    h.minimum h.bad h.degreeCap (h.mass.symm▸h.mass_bounds.1) (h.mass.symm▸h.xHigh)
    h.bisection h.trisection _ _ _ k s p e
  intro u
  obtain ⟨perm,_,eq⟩:=chosen_models E h.symmetry h.loopless h.triangleFree S w h.probability u
  exact ⟨perm,eq⟩

theorem CutInstance.marked (h:CutInstance idx E S w x z L) (k:MarkPrice) (used:Formula.marked k∈assignedMarks idx):
    0≤k.sign*average (typeMass (sample w 6) (drawType E S w)) (fun d=>markedMean (k.field (489/20000)) (archive.marked d)):=by
  apply marked_feature_prices E S w h.probability (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree) h.bad
      (by rw [h.mass];linarith only [h.xHigh]) (drawType E S w) archive.marked
      (fun u=>by obtain ⟨p,hp,_⟩:=chosen_models E h.symmetry h.loopless h.triangleFree S w h.probability u;exact ⟨p,hp⟩)
  exact original_mark_allowed idx _ _ h.branch k used
end
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.clipped
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.mass_bounds
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.ordinary
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.marked
