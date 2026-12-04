import Main_ForestArchivedDegreeGrid
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic NeighbourExpressions

def MultipliersCheck (w : Multipliers):Bool:=decide (0≤w.B ∧ 0≤w.K ∧ 0≤w.N)

def archivedTerminal (m : Method (n:=15)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ):Bool:=
  ((((decide (regularBox b bandBottom ∧ b.zl≤b.zh ∧ 0<n) && MultipliersCheck left) &&
    MultipliersCheck right) && panelChecked b d) && (List.finRange n).all (fun k=>d.passes n k.val)) &&
    (archivedGrid m b left .residual d.base.J d.base.bias fixed residual &&
     archivedGrid m b right .absolute d.base.J d.base.bias fixed absolute)

theorem archived_terminal_sound (m : Method (n:=15)) (b : OuterRecord) (d : PanelParameters)
    (left right : Multipliers) (fixed : Bool) (residual absolute : List Slab) (n : ℕ)
    (ok : archivedTerminal m b d left right fixed residual absolute n=true) {T : ℚ}
    (lower : bandBottom≤T) (upper : T≤bandTop) : JointBox (T:ℝ) b.box := by
  simp only [archivedTerminal,MultipliersCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨reg,ord,count⟩,lp⟩,rp⟩,domain⟩,grid⟩,l,r⟩:=ok
  apply archived_joint_terminal b d left right fixed n reg ord count lp rp domain
    (fun k=>grid k (List.mem_finRange k)) lower upper
  intro x z i L _ inside
  exact ⟨grid_degree_receipt m b left .residual _ _ fixed residual l inside,
    grid_degree_receipt m b right .absolute _ _ fixed absolute r inside⟩
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.archived_terminal_sound
