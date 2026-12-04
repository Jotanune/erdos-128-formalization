import Main_ColoredRegionalSource
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts Minimum MaskCode PentagonGluing DegreeReduction CubicLaw PathStructure Forest
variable {I:Type} [Fintype I] [DecidableEq I]

def allMinimumMasses (E:I→I→Prop) [DecidableRel E] (w:V I):Prop:=
  ∀ S,TraceCut.orientedMinimum E w S→3/8<value w S ∧ value w S<4339/10000

def exteriorMasses (E:I→I→Prop) [DecidableRel E] (w:V I):Prop:=
  ∀ S,TraceCut.orientedMinimum E w S→3/8<value w S ∧ value w S<23/50

/-- Each field is a distinct, previously certified regional exclusion at its original threshold.
The right-tail, density and affine exclusions each assume an interval for every smaller minimum shore. -/
structure EarlierCutBounds (E:I→I→Prop) [DecidableRel E] (w:V I):Prop where
  lowCut:∀ S,TraceCut.orientedMinimum E w S→insideCost (matrixOf E) w S≤411/10000→beta (matrixOf E) w<489/20000
  outsideMass:∀ S,TraceCut.orientedMinimum E w S→411/10000< insideCost (matrixOf E) w S→
    (value w S≤3/8 ∨ 23/50≤value w S)→beta (matrixOf E) w<489/20000
  upperMass:∀ S,TraceCut.orientedMinimum E w S→411/10000< insideCost (matrixOf E) w S→
    exteriorMasses E w→4339/10000≤value w S→beta (matrixOf E) w<488999/20000000
  lowDensity:∀ S,TraceCut.orientedMinimum E w S→411/10000< insideCost (matrixOf E) w S→
    allMinimumMasses E w→energy (matrixOf E) w≤151/1000→beta (matrixOf E) w<48899/2000000
  affine:∀ S,TraceCut.orientedMinimum E w S→411/10000< insideCost (matrixOf E) w S→
    allMinimumMasses E w→151/1000<energy (matrixOf E) w→
    insideCost (matrixOf E) w S+3/20*(energy (matrixOf E) w-151/1000)≤2/47→
    beta (matrixOf E) w<488899/20000000

theorem EarlierCutBounds.wedge {E:I→I→Prop} [DecidableRel E] {w:V I} (h:EarlierCutBounds E w)
    (sym:Symmetric E) (irr:Irreflexive E) (tf:TriangleFree E) (hw:capacities w)
    (cut:R4Rounding.LargeCut (2/47))
    (low:DensityCut (Set.Iio (2486/10000)) (1/25)) (high:DensityCut (Set.Ioi (3197/10000)) (1/25))
    (bad:489/20000≤beta (matrixOf E) w):TraceCut.strictWedge E w:=by
  let A:=matrixOf E
  have tr:=Deletion.matrix_triangle E sym irr tf
  have il (S:Finset I) (minS:TraceCut.orientedMinimum E w S):411/10000< insideCost A w S:=by
    by_contra! hlow
    exact bad.not_gt (h.lowCut S minS hlow)
  have extMass:exteriorMasses E w:=by
    intro S minS
    constructor
    · by_contra! below
      exact bad.not_gt (h.outsideMass S minS (il S minS) (Or.inl below))
    · by_contra! above
      exact bad.not_gt (h.outsideMass S minS (il S minS) (Or.inr above))
  have masses:allMinimumMasses E w:=by
    intro S minS
    refine ⟨(extMass S minS).1, ?_⟩
    by_contra! above
    exact bad.not_gt ((h.upperMass S minS (il S minS) extMass above).trans (by norm_num))
  intro S minS
  have P:151/1000<energy A w:=by
    by_contra! below
    exact bad.not_gt ((h.lowDensity S minS (il S minS) masses below).trans (by norm_num))
  have aff:2/47< insideCost A w S+3/20*(energy A w-151/1000):=by
    by_contra! below
    exact bad.not_gt ((h.affine S minS (il S minS) masses P below).trans (by norm_num))
  obtain ⟨U,_,uc,_⟩:=minimum_from_unweighted A tr hw cut
  have top:energy A w≤3197/20000:=by
    by_contra! above
    obtain ⟨V,vc⟩:=density_cut_bounds A tr w hw low high (Or.inr (by linarith only [above]))
    have clash:insideCost A w S≤1/25:=(minS.2 V).trans vc
    linarith only [il S minS,clash]
  exact ⟨il S minS,(minS.2 U).trans uc,P,top,aff,masses S minS⟩

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.EarlierCutBounds.wedge
