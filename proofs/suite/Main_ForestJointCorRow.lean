import Main_ForestJointCorEnergy
import Main_ForestPricedTable
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions DegreeTape

def energyDomain (r : JointRecord) : Bool :=
  let b:=r.region
  decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 3/8≤b.xl ∧ 0<r.cells) &&
    MultipliersCheck r.left && MultipliersCheck r.right &&
    fastPanel (fast b (prepared b)) b r.energy &&
    (List.finRange r.cells).all (fun k => r.energy.passes r.cells k.val)

def strongRow (r : JointRecord) : Bool :=
  energyDomain r &&
    pricedSmoothGrid r.region r.left .residual r.energy.base.J r.energy.base.bias r.fixed r.residual &&
    pricedSmoothGrid r.region r.right .absolute r.energy.base.J r.energy.base.bias r.fixed r.absolute

theorem strong_row_terminal (r : JointRecord) (h : strongRow r=true) {T : ℚ}
    (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) r.region.box := by
  simp only [strongRow,energyDomain,MultipliersCheck,priced_smooth_grid,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,and_assoc] at h
  obtain ⟨reg,ord,right,count,lb,lk,ln,rb,rk,rn,dom,bills,lg,rg⟩:=h
  apply joint_correlated_energy r.region r.energy r.left r.right r.fixed r.cells reg ord count
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr right : (((3/8:ℚ):ℝ)≤r.region.xl)))
    ⟨lb,lk,ln⟩ ⟨rb,rk,rn⟩ dom (fun k=>bills k (List.mem_finRange k)) lo hi
  intro x z i L point inside
  exact ⟨raw_grid_receipt _ _ _ _ _ _ _ _ lg lo hi point inside,
    raw_grid_receipt _ _ _ _ _ _ _ _ rg lo hi point inside⟩

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.strong_row_terminal
