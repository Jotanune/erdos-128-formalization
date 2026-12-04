import Main_ForestCellReplay
namespace SparseHalfSuite.Cuts
noncomputable section
structure RationalPanel where
  rlo : ℚ
  rhi : ℚ
  dmax : ℚ
  mlo : ℚ
  mhi : ℚ
  J : ℚ
  Aupper : ℚ
  degreeCost : ℚ
  xloylo : ℚ
  xhiyhi : ℚ
  yhi : ℚ
  xhi : ℚ
  cross : ℚ
  imbalance : ℚ
  bias : ℚ
  price : ℚ

def RationalPanel.purity (b : RationalPanel) :=
  2*(b.rlo-2*b.mhi-4*b.J)^2/(b.rhi*(1-2*b.mlo/b.dmax))
def RationalPanel.bx (b : RationalPanel) :=
  max 0 (b.degreeCost*b.J+min 0 (2*b.Aupper-b.degreeCost)*b.mlo)
def RationalPanel.saving (b : RationalPanel) := b.purity-b.imbalance*b.bias
def RationalPanel.cost (b : RationalPanel) :=
  b.bx/b.rlo+b.yhi^2*b.J+b.cross/2-
    (b.xloylo*max 0 b.saving+b.xhiyhi*min 0 b.saving)/4
def RationalPanel.skew (b : RationalPanel) (T : ℚ) :=
  min (min 1 (b.yhi*b.imbalance+b.xhi*b.bias)) (b.price/(4*T))

def RationalPanel.lift (b : RationalPanel) : DegreeCell:=
  ⟨b.rlo, b.rhi, b.dmax, b.mlo, b.mhi, b.J, b.Aupper, b.degreeCost, b.xloylo, b.xhiyhi, b.yhi, b.xhi, b.cross, b.imbalance, b.bias, b.price⟩

theorem panel_purity_cast (b : RationalPanel) : ((b.purity:ℚ):ℝ)=b.lift.purity := by
  dsimp only [RationalPanel.purity,DegreeCell.purity,RationalPanel.lift];push_cast;rfl

theorem panel_bx_cast (b : RationalPanel) : ((b.bx:ℚ):ℝ)=b.lift.bx := by
  dsimp only [RationalPanel.purity,DegreeCell.purity,RationalPanel.bx,DegreeCell.bx,RationalPanel.lift];push_cast;rfl

theorem panel_saving_cast (b : RationalPanel) : ((b.saving:ℚ):ℝ)=b.lift.saving := by
  dsimp only [RationalPanel.purity,DegreeCell.purity,RationalPanel.bx,DegreeCell.bx,RationalPanel.saving,DegreeCell.saving,RationalPanel.lift];push_cast;rfl

theorem panel_cost_cast (b : RationalPanel) : ((b.cost:ℚ):ℝ)=b.lift.cost := by
  dsimp only [RationalPanel.purity,DegreeCell.purity,RationalPanel.bx,DegreeCell.bx,RationalPanel.saving,DegreeCell.saving,RationalPanel.cost,DegreeCell.cost,RationalPanel.lift];push_cast;rfl

theorem panel_skew_cast (b : RationalPanel) (T : ℚ) : ((b.skew T:ℚ):ℝ)=b.lift.skew T := by
  dsimp only [RationalPanel.purity,DegreeCell.purity,RationalPanel.bx,DegreeCell.bx,RationalPanel.saving,DegreeCell.saving,RationalPanel.cost,DegreeCell.cost,RationalPanel.skew,DegreeCell.skew,RationalPanel.lift];push_cast;rfl

def RationalPanel.terminal (b : RationalPanel) (floor T : ℚ):Bool:=
  decide (b.cost<floor ∨ b.cost+b.price*b.skew T-2*T*(b.skew T)^2<2*T)

theorem rational_panel_terminal (b : RationalPanel) (floor T : ℚ) (ok : b.terminal floor T=true) {i : ℝ} (low : (floor : ℝ) ≤ i) :
    b.lift.cost < i ∨ b.lift.cost+b.lift.price*b.lift.skew T-2*T*(b.lift.skew T)^2<2*T := by
  rcases of_decide_eq_true ok with cut|half
  · exact Or.inl ((panel_cost_cast b ▸ (Rat.cast_lt.mpr cut : (b.cost:ℝ)<floor)).trans_le low)
  · right
    have hh : ((b.cost+b.price*b.skew T-2*T*(b.skew T)^2:ℚ):ℝ)<((2*T:ℚ):ℝ):=Rat.cast_lt.mpr half
    push_cast at hh
    simpa only [panel_cost_cast,panel_skew_cast,RationalPanel.lift] using hh
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.panel_purity_cast
#print axioms SparseHalfSuite.Cuts.panel_bx_cast
#print axioms SparseHalfSuite.Cuts.panel_saving_cast
#print axioms SparseHalfSuite.Cuts.panel_cost_cast
#print axioms SparseHalfSuite.Cuts.panel_skew_cast
#print axioms SparseHalfSuite.Cuts.rational_panel_terminal
