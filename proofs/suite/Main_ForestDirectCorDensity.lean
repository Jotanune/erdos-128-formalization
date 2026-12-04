import Main_ForestDirectCorTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions

def densityClip (b : OuterRecord):OuterRecord:=
  {b with ll:=max b.ll ((2486/20000-b.ih)/(b.xh*(1-b.xh))),
          lh:=min b.lh ((3197/20000-b.il)/(b.xl*(1-b.xl)))}

/-- A physical point above the target must lie between the two edge-density
thresholds. Cutting the fourth coordinate here preserves every such point. -/
theorem density_clip_fits (b : OuterRecord) {T x z i L : ℝ} (fit : InBox (coord4 x z i L) b.box)
    (physical : ForestOuter T x z i L) (start : 0<(b.xl:ℝ)) (finish : (b.xh:ℝ)<1/2)
    (left : 0≤(b.ll:ℝ)) : InBox (coord4 x z i L) (densityClip b).box:=by
  have xlo : (b.xl:ℝ)≤x:=(fit 0).1
  have xhi : x≤(b.xh:ℝ):=(fit 0).2
  have ilo : (b.il:ℝ)≤ i:=(fit 2).1
  have ihi : i≤(b.ih:ℝ):=(fit 2).2
  have Llo : (b.ll:ℝ)≤L:=(fit 3).1
  have Lhi : L≤(b.lh:ℝ):=(fit 3).2
  have non:=left.trans Llo
  obtain ⟨_,_,_,_,_,_,pl,ph,_⟩:=physical
  obtain ⟨_,_,xy,xY,_⟩:=basic_coordinate_bounds start.le xlo xhi finish
  have hlo : 0<(b.xl:ℝ)*(1-(b.xl:ℝ)):=mul_pos start (by linarith only [xlo,xhi,finish])
  have hhi : 0<(b.xh:ℝ)*(1-(b.xh:ℝ)):=mul_pos ((start.trans_le xlo).trans_le xhi) (by linarith only [finish])
  have lv : (2486/20000-(b.ih:ℝ))/((b.xh:ℝ)*(1-(b.xh:ℝ)))≤L:=by
    apply (div_le_iff₀ hhi).mpr
    linarith only [pl,ihi,mul_le_mul_of_nonneg_right xY non]
  have uv : L≤(3197/20000-(b.il:ℝ))/((b.xl:ℝ)*(1-(b.xl:ℝ))):=by
    apply (le_div_iff₀ hlo).mpr
    linarith only [ph,ilo,mul_le_mul_of_nonneg_right xy non]
  intro k
  fin_cases k
  · exact fit 0
  · exact fit 1
  · exact fit 2
  · change ((max b.ll ((2486/20000-b.ih)/(b.xh*(1-b.xh))):ℚ):ℝ)≤L ∧
      L≤((min b.lh ((3197/20000-b.il)/(b.xl*(1-b.xl))):ℚ):ℝ)
    push_cast
    exact ⟨max_le Llo lv,le_min Lhi uv⟩

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.density_clip_fits
