import Main_ColoredClippedCoordinates
namespace SparseHalfSuite.ColoredCuts
open Cuts Cuts.NeighbourExpressions Forest

def clippedCrossLow (r : CutPrices):ℚ:=r.region.xl*(1-r.region.xl)*crossDensityFloor r.region
def clippedCrossHigh (r : CutPrices):ℚ:=r.region.xh*(1-r.region.xh)*densityRoof r
def clippedTotalLow (r : CutPrices):ℚ:=max (151/1000) (r.il+clippedCrossLow r)
def clippedTotalHigh (r : CutPrices):ℚ:=min (3197/20000) (r.ih+clippedCrossHigh r)

theorem product_range (r : CutPrices) (ok : r.check=true) {x z i L : ℝ} (d : PriceDomain r.region x z i L):
    let C:=x*(1-x)*L
    (clippedCrossLow r:ℝ)≤C ∧ C≤(clippedCrossHigh r:ℝ) ∧ (clippedTotalLow r:ℝ)≤ i+C ∧
    i+C≤(clippedTotalHigh r:ℝ) ∧ (crossDensityFloor r.region:ℝ)*(x*(1-x))≤C ∧ C≤(densityRoof r:ℝ)*(x*(1-x)):=by
  intro C
  have ⟨l,u,xl,xu⟩:=clipped_density r ok d
  have ⟨xx,xx',il,ih,_,_,_,_,_,_,_,_,_,_,_⟩:=r.physical ok d.membership d.floor d.pure d.low d.shore d.purchase d.flip d.edgeLow d.edgeHigh d.affine
  simp only [CutPrices.check,decide_eq_true_eq] at ok
  have ll : (0:ℝ)≤r.region.ll:=Rat.cast_nonneg.mpr ok.2.2.2.2.1
  have low : (0:ℝ)≤crossDensityFloor r.region:=by unfold crossDensityFloor;push_cast;exact ll.trans (le_max_left _ _)
  have xl0 : ((3/8:ℚ):ℝ)≤(r.region.xl:ℝ):=Rat.cast_le.mpr ok.1
  have xh0 : (r.region.xh:ℝ)≤((4339/10000:ℚ):ℝ):=Rat.cast_le.mpr ok.2.1
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at xl0 xh0
  have xy0 : 0≤x*(1-x):=mul_nonneg (by linarith only [xl0,xx]) (by linarith only [xh0,xx'])
  have lC : (clippedCrossLow r:ℝ)≤C:=by unfold clippedCrossLow;push_cast;exact mul_le_mul xl l low xy0
  have hC : C≤(clippedCrossHigh r:ℝ):=by unfold clippedCrossHigh;push_cast;exact mul_le_mul xu u (low.trans l) (xy0.trans xu)
  refine ⟨lC,hC,?_,?_,?_,?_⟩
  · unfold clippedTotalLow;push_cast;exact max_le d.edgeLow (add_le_add il lC)
  · unfold clippedTotalHigh;push_cast;exact le_min d.edgeHigh (add_le_add ih hC)
  · exact (mul_le_mul_of_nonneg_right l xy0).trans_eq (mul_comm _ _)
  · exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right u xy0)

end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.product_range
