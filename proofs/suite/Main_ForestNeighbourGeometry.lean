import Main_ForestPureTable
import Main_ForestNeighbourPrices
namespace SparseHalfSuite.Cuts
open Forest
noncomputable section

def OuterRecord.xyLo (b : OuterRecord) := b.xl*(1-b.xl)
def OuterRecord.xyHi (b : OuterRecord) := b.xh*(1-b.xh)
def OuterRecord.priceHi (b : OuterRecord) (T : ℚ) := min (b.price T) (b.ih+b.xyHi*b.lh)
def OuterRecord.denLo (b : OuterRecord) (T : ℚ) :=
  max (1-b.lh) (1-(b.priceHi T-b.cost T)/b.xyLo)

theorem outer_density_ceiling {T x z i L : ℝ} (phys : ForestOuter T x z i L) (b : OuterRecord)
    (inside : InBox (coord4 x z i L) b.box) {u : ℚ} (eq : (u:ℝ)=T) (tp : 0≤T)
    (xl : 1/3≤(b.xl:ℝ)) (xh : (b.xh:ℝ)≤1/2) (zl : 0≤(b.zl:ℝ))
    (zh : (b.zh:ℝ)≤1) (ll : 0≤(b.ll:ℝ)) :
    let P:=i+x*(1-x)*L
    (b.cost u:ℝ)≤ i ∧ P≤b.priceHi u ∧ (b.denLo u:ℝ)≤1-L := by
  intro P
  have xs:=inside 0;have zs:=inside 1;have cs:=inside 2;have ls:=inside 3
  change (b.xl:ℝ)≤x ∧ x≤b.xh at xs
  change (b.zl:ℝ)≤z ∧ z≤b.zh at zs
  change (b.il:ℝ)≤ i ∧ i≤b.ih at cs
  change (b.ll:ℝ)≤L ∧ L≤b.lh at ls
  obtain ⟨jom,_⟩:=shore_energy_enclosure tp xl xs.1 xs.2 xh (zl.trans zs.1) zs.1 zs.2 (zs.2.trans zh)
  have pay := phys.2.2.2.2.1
  have env := envelope_decreasing xl xs.1
  have cost : (b.cost u:ℝ)≤ i := by rw [record_cost_cast,eq];exact max_le cs.1 (by linarith only [jom,pay,env])
  have fall := phys.2.2.2.2.2.2.2.2
  have raw := phys.2.2.2.2.2.2.2.1
  have price : P≤(b.price u:ℝ) := by
    unfold OuterRecord.price
    by_cases tilted : (1/25)/(1-1/42)^2<b.cost u
    · rw [if_pos tilted];push_cast
      have g : ((1/25)/(1-1/42)^2:ℝ)<b.cost u := by rw [←show (((1/25)/(1-1/42)^2:ℚ):ℝ)=(1/25)/(1-1/42)^2 by norm_num];exact Rat.cast_lt.mpr tilted
      exact (fall (g.trans_le cost)).le
    · rw [if_neg tilted];push_cast;dsimp [P];linarith only [raw]
  have low : (b.xyLo:ℝ)≤x*(1-x) := by
    unfold OuterRecord.xyLo;push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr xs.1) (show 0≤1-x-(b.xl:ℝ) by linarith only [xs.1,xs.2,xh])]
  have hi : x*(1-x)≤(b.xyHi:ℝ) := by
    unfold OuterRecord.xyHi;push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr xs.2) (show 0≤1-x-(b.xh:ℝ) by linarith only [xs.2,xh])]
  have pos : 0<(b.xyLo:ℝ) := by
    unfold OuterRecord.xyLo;push_cast
    exact mul_pos (by linarith only [xl]) (by linarith only [xs.1,xs.2,xh])
  have L0 := ll.trans ls.1
  have cap : P≤(b.priceHi u:ℝ) := by
    unfold OuterRecord.priceHi;push_cast
    exact le_min price (add_le_add cs.2 (mul_le_mul hi ls.2 L0 (pos.le.trans (low.trans hi))))
  have frac : L≤((b.priceHi u:ℝ)-(b.cost u:ℝ))/(b.xyLo:ℝ) := by
    apply (le_div_iff₀ pos).mpr
    have bill:=mul_le_mul_of_nonneg_right low L0
    dsimp only [P] at cap;linarith only [cost,bill,cap]
  refine ⟨cost,cap,?_⟩
  unfold OuterRecord.denLo;push_cast;exact max_le (by linarith only [ls.2]) (by linarith only [frac])
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.outer_density_ceiling
