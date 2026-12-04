import Main_ForestNeighbourRecord
import Main_ForestThresholdBand
namespace SparseHalfSuite.Cuts.NeighbourExpressions
open Forest ForestArithmetic QInterval
noncomputable section

def bandBox (b : OuterRecord) : Fin 11→QInterval :=
  let ylo:=1-b.xh
  let yhi:=1-b.xl
  let pl:=(1/2)/yhi
  let pu:=(1/2)/ylo
  ![⟨ylo^2,yhi^2⟩,⟨b.xyLo,b.xyHi⟩,⟨pl,pu⟩,⟨1-pu,1-pl⟩,⟨b.xl/yhi,b.xh/ylo⟩,
    ⟨b.muFloor bandBottom bandTop,b.muRoof bandBottom bandTop⟩,⟨b.jFloor bandBottom bandTop,b.jRoof bandBottom bandTop⟩,point b.ih,point (b.priceHi bandBottom),⟨bandBottom,bandTop⟩,point (b.denLo bandBottom)]

theorem point_in_band {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (regular : regularBox b T)
    (tv : bandBottom≤T) (vu : T≤bandTop) (order : b.zl≤b.zh)
    (input : InBox (coord4 x z i L) b.box) (phys : ForestOuter T x z i L) :
    BoxContains (bandBox b) (prices T x z b.ih (b.priceHi bandBottom) (b.denLo bandBottom)) := by
  obtain ⟨tp,xx,xb,zl,zh,ll⟩:=regular
  have xs:=input 0;have zs:=input 1
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.zl:ℝ)≤z ∧ z≤b.zh at zs
  have small : (b.xh:ℝ)<1/2 := by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_lt.mpr xb
  have xlo : 1/3≤(b.xl:ℝ) := by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr xx
  have limits:=basic_coordinate_bounds (show 0≤(b.xl:ℝ) by linarith only [xlo]) xs.1 xs.2 small
  dsimp only at limits
  rcases limits with ⟨ylo,yhi,xylo,xyhi,plo,phi,hlo,hhi⟩
  obtain ⟨ml,mu,jl,ju⟩:=energy_coordinate_bounds b T rfl phys (by exact_mod_cast tp)
    xlo xs.1 xs.2 small (by exact_mod_cast zl) zs.1 zs.2 (by exact_mod_cast zh)
  have ⟨floor,roof,low,high⟩:=interval_shore_energy b tv vu zl order zh
  intro k;fin_cases k <;> dsimp only [bandBox,prices,values,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Fin.zero_eta,Contains,OuterRecord.xyLo,OuterRecord.xyHi,point] <;> push_cast
  · exact ⟨ylo,yhi⟩
  · exact ⟨xylo,xyhi⟩
  · exact ⟨plo,phi⟩
  · exact ⟨sub_le_sub_left phi _,sub_le_sub_left plo _⟩
  · exact ⟨hlo,hhi⟩
  · exact ⟨(Rat.cast_le.mpr low).trans ml,mu.trans (Rat.cast_le.mpr high)⟩
  · exact ⟨(Rat.cast_le.mpr floor).trans jl,ju.trans (Rat.cast_le.mpr roof)⟩
  all_goals first | exact ⟨le_rfl,le_rfl⟩ | exact ⟨Rat.cast_le.mpr tv,Rat.cast_le.mpr vu⟩

theorem payment_mono (b : OuterRecord) {t v : ℚ} (tv : t≤v) (z0 : 0≤b.zl) (zz : b.zl≤b.zh) (z1 : b.zh≤1)
    (xy : 0≤b.xyLo) : b.priceHi v≤b.priceHi t ∧ b.denLo t≤b.denLo v := by
  have cost:=corner_cost_mono b tv z0 z1 zz
  have price : b.price v≤b.price t:=by
    unfold OuterRecord.price;split_ifs <;> norm_num
    linarith
  have top : b.priceHi v≤b.priceHi t:=min_le_min_right _ price
  refine ⟨top,max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub top cost) xy) _)⟩
end
end SparseHalfSuite.Cuts.NeighbourExpressions
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.point_in_band
#print axioms SparseHalfSuite.Cuts.NeighbourExpressions.payment_mono
