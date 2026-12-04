import Main_ForestNeighbourBandCheck
import Main_ForestPanelReader
import Main_ForestDirectRoof
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest ForestArithmetic NeighbourExpressions
noncomputable section

def baseBox (b : OuterRecord) : Fin 15→QInterval :=
  Fin.append (bandBox b) ![⟨b.xl,b.xh⟩,⟨1-b.xh,1-b.xl⟩,⟨b.il,b.ih⟩,⟨b.ll,b.lh⟩]

def entries (b : OuterRecord) (T x z i L : ℝ) : Fin 15→ℝ :=
  Fin.append (prices T x z b.ih (b.priceHi bandBottom) (b.denLo bandBottom)) ![x,1-x,i,L]

theorem entry_bounds {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (low : bandBottom≤T) (high : T≤bandTop)
    (regular : regularBox b T) (order : b.zl≤b.zh) (point : InBox (coord4 x z i L) b.box)
    (phy : ForestOuter T x z i L) : BoxContains (baseBox b) (entries b T x z i L) := by
  let left:=point_in_band b T regular low high order point phy
  have xx:=point 0;have ii:=point 2;have ell:=point 3
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xx
  change (b.il:ℝ)≤ i ∧ i≤b.ih at ii
  change (b.ll:ℝ)≤L ∧ L≤b.lh at ell
  intro k
  refine Fin.addCases (m:=11) (n:=4) (motive:=fun j=>(baseBox b j).Contains (entries b T x z i L j)) ?_ ?_ k
  · intro j;simpa only [baseBox,entries,Fin.append_left] using left j
  · intro j;simp only [baseBox,entries,Fin.append_right];fin_cases j
    · exact xx
    · change ((1-b.xh:ℚ):ℝ)≤1-x ∧ 1-x≤((1-b.xl:ℚ):ℝ)
      push_cast;exact ⟨sub_le_sub_left xx.2 _,sub_le_sub_left xx.1 _⟩
    · exact ii
    · exact ell

theorem physical_prices {x z i L : ℝ} (b : OuterRecord) (T : ℚ) (low : bandBottom≤T)
    (regular : regularBox b T) (order : b.zl≤b.zh) (point : InBox (coord4 x z i L) b.box)
    (phy : ForestOuter T x z i L) :
    0<x ∧ x<1/2 ∧ i≤b.ih ∧ i+x*(1-x)*L≤b.priceHi bandBottom ∧
    (b.denLo bandBottom:ℝ)≤1-L ∧ 0≤shoreJ T x z ∧ (b.cost bandBottom:ℝ)≤ i := by
  obtain ⟨tp,xx,xb,zl,zh,ll⟩:=regular
  have xs:=point 0;have cs:=point 2
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.il:ℝ)≤ i ∧ i≤b.ih at cs
  have small : (b.xh:ℝ)<1/2 := by rw [←show ((1/2:ℚ):ℝ)=1/2 by norm_num];exact Rat.cast_lt.mpr xb
  have xlo : 1/3≤(b.xl:ℝ) := by rw [←show ((1/3:ℚ):ℝ)=1/3 by norm_num];exact Rat.cast_le.mpr xx
  have pos : 0≤(T:ℝ):=by exact_mod_cast tp
  have ⟨minCost,cap,den⟩:=outer_density_ceiling phy b point rfl pos xlo small.le (by exact_mod_cast zl) (by exact_mod_cast zh) (by exact_mod_cast ll)
  have non : 0≤b.xyLo:=mul_nonneg (by linarith) (by linarith [show b.xl≤b.xh from Rat.cast_le.mp (xs.1.trans xs.2)])
  have ⟨price,rate⟩:=payment_mono b low zl order zh non
  have jn : 0≤shoreJ T x z := (mul_nonneg (show 0≤4*(T:ℝ) by linarith) (sq_nonneg _)).trans phy.2.2.2.1
  exact ⟨by linarith only [xlo,xs.1],xs.2.trans_lt small,cs.2,cap.trans (Rat.cast_le.mpr price),(Rat.cast_le.mpr rate).trans den,jn,(Rat.cast_le.mpr (corner_cost_mono b low zl zh order)).trans minCost⟩

end
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.entry_bounds
#print axioms SparseHalfSuite.Cuts.DirectPanels.physical_prices
