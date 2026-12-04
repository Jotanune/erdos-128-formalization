import Main_ColoredPhysicalPrices
import Main_ForestArithmeticExpressions
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest ForestArithmetic

def densityRoof (r : CutPrices):ℚ:=
  min r.region.lh ((3197/20000-r.il)/(r.region.xl*(1-r.region.xl)))

/-- In all seventeen archived cells these two ceilings already attain the
historical clipped endpoint. The finite comparison is made on the actual
rational records. -/
theorem clipped_density (r : CutPrices) (ok : r.check=true) {x z i L : ℝ}
    (d : PriceDomain r.region x z i L) :
    (crossDensityFloor r.region:ℝ)≤L ∧ L≤(densityRoof r:ℝ) ∧
    (r.region.xl:ℝ)*(1-(r.region.xl:ℝ))≤x*(1-x) ∧ x*(1-x)≤(r.region.xh:ℝ)*(1-(r.region.xh:ℝ)):=by
  let b:=r.region
  have fit:=d.membership
  obtain ⟨rxl,rxh,il,_,jl,_,_,_,_,_,_,_,_,_,_⟩:=r.physical ok fit d.floor d.pure d.low d.shore d.purchase d.flip d.edgeLow d.edgeHigh d.affine
  simp only [CutPrices.check,decide_eq_true_eq] at ok
  obtain ⟨xl,xh,_,_,ll,j0,_,_,pj,_⟩:=ok
  have xl' : ((3/8:ℚ):ℝ)≤(b.xl:ℝ):=Rat.cast_le.mpr xl
  have xh' : (b.xh:ℝ)≤((4339/10000:ℚ):ℝ):=Rat.cast_le.mpr xh
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at xl' xh'
  have start : (1/3:ℝ)≤b.xl:=by linarith only [xl']
  have finish : (b.xh:ℝ)<1/2:=by linarith only [xh']
  have pos : (0:ℝ)<b.xl:=by linarith only [start]
  have first : (b.xl:ℝ)≤x:=(fit 0).1
  have last : x≤(b.xh:ℝ):=(fit 0).2
  have rawL : (b.ll:ℝ)≤L:=(fit 3).1
  have L0 : 0≤L:=(Rat.cast_nonneg.mpr ll).trans rawL
  have jm : (chargedFloor b:ℝ)≤shoreJ coloredThreshold x z:=by rwa [pj] at jl
  have cs:=colored_cost_bounds b fit start finish (Rat.cast_nonneg.mpr ll) (Rat.cast_nonneg.mpr j0)
    jm d.low d.shore d.purchase d.flip d.edgeLow d.edgeHigh
  have xy:=basic_coordinate_bounds pos.le first last finish
  refine ⟨cs.2.2.1,?_,xy.2.2.1,xy.2.2.2.1⟩
  unfold densityRoof;push_cast
  apply le_min (fit 3).2
  apply (le_div_iff₀ (mul_pos pos (by linarith only [first,last,finish] : 0<1-(b.xl:ℝ)))).mpr
  change L*((b.xl:ℝ)*(1-(b.xl:ℝ)))≤3197/20000-r.il
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right xy.2.2.1 L0).trans (by linarith only [il,d.edgeHigh])

def wedgeBox (r : CutPrices):Fin 4→QInterval:=
  ![⟨r.region.xl,r.region.xh⟩,⟨r.jl,r.jh⟩,⟨r.il,r.ih⟩,⟨crossDensityFloor r.region,densityRoof r⟩]

theorem wedge_box_contains (r : CutPrices) (ok : r.check=true) {x z i L : ℝ}
    (d : PriceDomain r.region x z i L) :
    BoxContains (wedgeBox r) ![x,shoreJ coloredThreshold x z,i,L]:=by
  obtain ⟨xl,xh,il,ih,jl,jh,_⟩:=r.physical ok d.membership d.floor d.pure d.low d.shore d.purchase d.flip d.edgeLow d.edgeHigh d.affine
  obtain ⟨ll,lh,_⟩:=clipped_density r ok d
  intro k
  fin_cases k <;> first | exact ⟨xl,xh⟩ | exact ⟨jl,jh⟩ | exact ⟨il,ih⟩ | exact ⟨ll,lh⟩
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.clipped_density
#print axioms SparseHalfSuite.ColoredCuts.wedge_box_contains
