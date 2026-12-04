import Main_ForestFrozenGrid
import Main_ForestJointCorRow
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def legacyEnergy (r : JointRecord) : Bool :=
  let b:=r.region
  decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<r.cells) &&
    MultipliersCheck r.left && MultipliersCheck r.right && panelChecked b r.energy &&
    (List.finRange r.cells).all (fun k=>r.energy.passes r.cells k.val)

def frozenRow (strong : Bool) (r : JointRecord) : Bool :=
  (if strong then Correlated.energyDomain r else legacyEnergy r) &&
    frozenGrid r.region r.left .residual r.energy.base.J r.energy.base.bias r.fixed r.residual &&
    frozenGrid r.region r.right .absolute r.energy.base.J r.energy.base.bias r.fixed r.absolute

theorem frozen_row_terminal (strong : Bool) (r : JointRecord) (h : frozenRow strong r=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) r.region.box := by
  obtain ⟨dom,lg,rg⟩ : (if strong then Correlated.energyDomain r else legacyEnergy r)=true ∧
      frozenGrid r.region r.left .residual r.energy.base.J r.energy.base.bias r.fixed r.residual=true ∧
      frozenGrid r.region r.right .absolute r.energy.base.J r.energy.base.bias r.fixed r.absolute=true := by
    simpa only [frozenRow,Bool.and_eq_true,and_assoc] using h
  cases strong with
  | false =>
    simp only [Bool.false_eq_true,if_false,legacyEnergy,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,and_assoc] at dom
    obtain ⟨reg,ord,count,lp,rp,energy,cells⟩:=dom
    apply archived_joint_terminal r.region r.energy r.left r.right r.fixed r.cells reg ord count
      (by simpa only [MultipliersCheck,decide_eq_true_eq,Multipliers.positive] using lp)
      (by simpa only [MultipliersCheck,decide_eq_true_eq,Multipliers.positive] using rp) energy (fun k=>cells k (List.mem_finRange k)) lo hi
    intro x z i L point inside
    exact ⟨frozen_grid_receipt _ _ _ _ _ _ _ lg lo hi point inside,
      frozen_grid_receipt _ _ _ _ _ _ _ rg lo hi point inside⟩
  | true =>
    simp only [if_true,Correlated.energyDomain,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,and_assoc] at dom
    obtain ⟨reg,ord,right,count,lp,rp,energy,cells⟩:=dom
    apply Correlated.joint_correlated_energy r.region r.energy r.left r.right r.fixed r.cells reg ord count
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le.mpr right : (((3/8:ℚ):ℝ)≤r.region.xl)))
      (by simpa only [MultipliersCheck,decide_eq_true_eq,Multipliers.positive] using lp)
      (by simpa only [MultipliersCheck,decide_eq_true_eq,Multipliers.positive] using rp) energy (fun k=>cells k (List.mem_finRange k)) lo hi
    intro x z i L point inside
    exact ⟨frozen_grid_receipt _ _ _ _ _ _ _ lg lo hi point inside,
      frozen_grid_receipt _ _ _ _ _ _ _ rg lo hi point inside⟩

def frozenTable (strong : Bool) (s : String) (n : ℕ) : Bool :=
  match readJoints s with
  | none=>false
  | some rows=>decide (rows.length=n) && rows.all (frozenRow strong)

theorem frozen_table_terminal {strong : Bool} {s : String} {n : ℕ}
    (pass : frozenTable strong s n=true) {rs : List JointRecord} (read : readJoints s=some rs)
    {r : JointRecord} (mem : r∈rs) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) r.region.box := by
  have ok : rs.length=n ∧ rs.all (frozenRow strong)=true := by simpa [frozenTable,read] using pass
  exact frozen_row_terminal strong r (List.all_eq_true.mp ok.2 r mem) lo hi
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_row_terminal
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.frozen_table_terminal
