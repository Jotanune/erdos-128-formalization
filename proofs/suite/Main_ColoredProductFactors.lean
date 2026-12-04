import Main_ColoredProductBounds
import Main_ColoredGeoProducts
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest Minimum
inductive IntervalField where
  | mass | internal | large | crossing | total | density | parameter
  deriving Fintype, DecidableEq

def fieldPair : IntervalField→PairKind
  | .mass=>.mass | .internal=>.internal | .large=>.large | .crossing=>.crossing | .total=>.total
  | .density=>.crossing | .parameter=>.large
def fieldRange (r : CutPrices):IntervalField→ℚ×ℚ
  | .mass=>(r.region.xl,r.region.xh)
  | .internal=>(r.il,r.ih)
  | .large=>(r.jl,r.jh)
  | .crossing=>(clippedCrossLow r,clippedCrossHigh r)
  | .total=>(clippedTotalLow r,clippedTotalHigh r)
  | .density=>(crossDensityFloor r.region,densityRoof r)
  | .parameter=>(r.region.zl,r.region.zh)

def fieldScale (r : CutPrices) (f : IntervalField):ℚ:=
  match f with
  | .density=>100 | .parameter=>1000
  | _=>1/max ((fieldRange r f).2-(fieldRange r f).1) (1/1000)

def boundFactor (r : CutPrices) (f : IntervalField) (upper : Bool) (k : PairKind):ℚ:=
  let ends:=fieldRange r f
  let v:=if upper then ends.2 else ends.1
  let unit (j:PairKind):ℚ:=if j=k then 1 else 0
  let bound:=match f with
    | .density=>v*unit .xy
    | .parameter=>v*((2/47-coloredThreshold)*unit .one+(1/4)*unit .mass-(1/2)*unit .xx)+
      (1-v)*4*coloredThreshold*unit .yy
    | _=>v*unit .one
  if upper then bound-unit (fieldPair f) else unit (fieldPair f)-bound

noncomputable section
theorem product_factors (r : CutPrices) (ok : r.check=true) {x z i L : ℝ} (d : PriceDomain r.region x z i L)
    (f : IntervalField) :
    0<(fieldScale r f:ℝ) ∧ ∀ u,0≤∑ k,(boundFactor r f u k:ℝ)*modelPair x i (shoreJ coloredThreshold x z) L k:=by
  constructor
  · cases f <;> simp only [fieldScale,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> norm_num
  · obtain ⟨xl,xh,il,ih,jl,jh,_,_,_,_,_,_,_,zl,zh⟩:=r.physical ok d.membership d.floor d.pure d.low d.shore d.purchase d.flip d.edgeLow d.edgeHigh d.affine
    obtain ⟨cl,ch,pl,ph,ll,lh⟩:=product_range r ok d
    have kinds : (univ:Finset PairKind)={.one,.mass,.xx,.yy,.xy,.internal,.large,.crossing,.total}:=by decide
    simp only [interpolateShore,firstShore,lastShore] at zl zh
    norm_num [coloredThreshold] at jl jh zl zh
    intro u
    cases f <;> cases u <;> simp [kinds,boundFactor,fieldPair,fieldRange,modelPair,coloredThreshold] <;> norm_num <;>
      linarith only [xl,xh,il,ih,jl,jh,cl,ch,pl,ph,ll,lh,zl,zh]

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
theorem interval_product_prices (E : I→I→Prop) [DecidableRel E] (S : Finset I) (w : V I) (hw : capacities w)
    (sy : Symmetric E) (ir : Irreflexive E) (tf : PathStructure.TriangleFree E) (tbl : GeometricTable K)
    (r : CutPrices) (ok : r.check=true) {x z L : ℝ}
    (mass : DegreeReduction.value w S=x) (j : energy (matrixOf E) (shore w Sᶜ)=shoreJ coloredThreshold x z)
    (crossing : form (matrixOf E) (shore w S) (shore w Sᶜ)=x*(1-x)*L)
    (d : PriceDomain r.region x z (insideCost (matrixOf E) w S) L):
    ∃ assign : (Fin 6→I)→K,
      (∀ u,∃ t,observation E S u=renameSix (tbl.representative (assign u)) t) ∧
      ∀ (f : IntervalField) (tag : ℕ),
      0≤(fieldScale r f:ℝ)*average (typeMass (sample w 6) assign)
        (geoCombination tbl (fun k=>(boundFactor r f false k:ℝ)) (fun k=>(boundFactor r f true k:ℝ)) tag):=by
  obtain ⟨assign,model,products⟩:=physical_product_rows E S tbl sy ir tf w hw
  refine ⟨assign,model,?_⟩
  intro f tag
  have b:=product_factors r ok d f
  have eq:=cut_pair_coordinates (matrixOf E) (Deletion.matrix_triangle E sy ir tf).symmetry w hw S mass j crossing
  rw [products]
  apply mul_nonneg b.1.le
  apply product_row_nonnegative E w hw S _ _ tag <;> rw [eq]
  · exact b.2 false
  · exact b.2 true
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.product_factors
#print axioms SparseHalfSuite.ColoredCuts.interval_product_prices
