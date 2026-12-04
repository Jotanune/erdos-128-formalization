import Main_ColoredScalarRecord
import Main_ColoredFlagGeometry
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Forest
inductive ScalarRow where
  | iLow | iHigh | jLow | jHigh | cLow | cHigh | pLow | pHigh | lLow | lHigh | affine | zLow | zHigh
  deriving DecidableEq, Fintype

/-- Coefficients multiply the physical expectations of one unconditioned
ordered pair. The two orientations of a crossing have already been averaged. -/
def scalarCoeffs (r : CutPrices) (kind : ScalarRow) (k : PairKind):ℚ:=
  let unit (a : PairKind):ℚ:=if k=a then 1 else 0
  let interp (z : ℚ):=(2/47-coloredThreshold)*z*unit .one-z/4*unit .xx+
    z/4*unit .xy+(1-z)*4*coloredThreshold*unit .yy
  match kind with
  | .iLow=>unit .internal-r.il*unit .one
  | .iHigh=>r.ih*unit .one-unit .internal
  | .jLow=>unit .large-r.jl*unit .one
  | .jHigh=>r.jh*unit .one-unit .large
  | .cLow=>unit .crossing-r.cl*unit .one
  | .cHigh=>r.ch*unit .one-unit .crossing
  | .pLow=>unit .total-r.pl*unit .one
  | .pHigh=>r.ph*unit .one-unit .total
  | .lLow=>unit .crossing-r.region.ll*unit .xy
  | .lHigh=>r.region.lh*unit .xy-unit .crossing
  | .affine=>unit .internal+(3/20)*unit .total-(61291/940000)*unit .one
  | .zLow=>unit .large-interp r.region.zl
  | .zHigh=>interp r.region.zh-unit .large

noncomputable def modelPair (x i j L : ℝ):PairKind→ℝ
  | .one=>1 | .mass=>x | .xx=>x^2 | .yy=>(1-x)^2 | .xy=>x*(1-x)
  | .internal=>i | .large=>j | .crossing=>x*(1-x)*L | .total=>i+x*(1-x)*L

noncomputable def linearSign (r : CutPrices) (x i j L : ℝ):ScalarRow→ℝ
  | .iLow=>i-r.il | .iHigh=>r.ih-i | .jLow=>j-r.jl | .jHigh=>r.jh-j
  | .cLow=>x*(1-x)*L-r.cl | .cHigh=>r.ch-x*(1-x)*L
  | .pLow=>i+x*(1-x)*L-r.pl | .pHigh=>r.ph-(i+x*(1-x)*L)
  | .lLow=>x*(1-x)*L-r.region.ll*(x*(1-x)) | .lHigh=>r.region.lh*(x*(1-x))-x*(1-x)*L
  | .affine=>i+(3/20)*(i+x*(1-x)*L)-61291/940000
  | .zLow=>j-interpolateShore x r.region.zl | .zHigh=>interpolateShore x r.region.zh-j

theorem scalar_sign_expansion (r : CutPrices) (x i j L : ℝ) (s : ScalarRow):
    (∑ k,(scalarCoeffs r s k:ℝ)*modelPair x i j L k)=linearSign r x i j L s:=by
  have kinds : (univ:Finset PairKind)={.one,.mass,.xx,.yy,.xy,.internal,.large,.crossing,.total}:=by decide
  cases s <;> simp [kinds,scalarCoeffs,linearSign,modelPair,interpolateShore,firstShore,lastShore,coloredThreshold] <;> ring

structure PriceDomain (b : OuterRecord) (x z i L : ℝ) : Prop where
  membership : InBox (coord4 x z i L) b.box
  floor : 4*(coloredThreshold:ℝ)*(1-x)^2≤shoreJ coloredThreshold x z
  pure : PureOuter coloredThreshold x z
  low : 1/25≤ i
  shore : shoreJ coloredThreshold x z≤ i
  purchase : (coloredThreshold:ℝ)≤ i-shoreJ coloredThreshold x z+cutEnvelope x
  flip : 2*shoreJ coloredThreshold x z/(1-x)^2≤x/(1-x)*L
  edgeLow : 151/1000≤ i+x*(1-x)*L
  edgeHigh : i+x*(1-x)*L≤3197/20000
  affine : 2/47≤ i+3/20*(i+x*(1-x)*L-151/1000)

theorem scalar_sign_nonnegative (r : CutPrices) (ok : r.check=true) (s : ScalarRow) {x z i L : ℝ}
    (law : PriceDomain r.region x z i L): 0≤linearSign r x i (shoreJ coloredThreshold x z) L s:=by
  obtain ⟨_,_,il,ih,jl,jh,cl,ch,pl,ph,ll,lh,aff,zl,zh⟩:=r.physical ok law.membership
    law.floor law.pure law.low law.shore law.purchase law.flip law.edgeLow law.edgeHigh law.affine
  cases s <;> simp only [linearSign] <;> first | assumption | apply sub_nonneg.mpr; assumption

end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.scalar_sign_expansion
#print axioms SparseHalfSuite.ColoredCuts.scalar_sign_nonnegative
