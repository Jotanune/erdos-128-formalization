import Main_ForestSharedGrid
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

inductive RowMethod where
  | plain | smooth
  deriving DecidableEq

def RowMethod.check (kind : RowMethod) (r : JointRecord):Bool:=
  match kind with
  | .plain=>sharedTerminal .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells
  | .smooth=>sharedRawTerminal (.centered [0,1,2]) r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells

def sharedTable (kind : RowMethod) (s : String) (size : ℕ):Bool:=
  match readJoints s with
  | none=>false
  | some rows=>decide (rows.length=size) && rows.all kind.check

theorem shared_table_rows (kind : RowMethod) (s : String) (size : ℕ) (passed : sharedTable kind s size=true)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):
    ∃ rows,readJoints s=some rows ∧ rows.length=size ∧ ∀ r∈rows,JointBox (T:ℝ) r.region.box:=by
  cases h:readJoints s with
  | none=>simp [sharedTable,h] at passed
  | some rs=>
    have guards : rs.length=size ∧ rs.all kind.check=true:=by simpa [sharedTable,h] using passed
    refine ⟨rs,rfl,guards.1,?_⟩
    intro r hr
    have pay:=List.all_eq_true.mp guards.2 r hr
    cases kind with
    | plain=>
      simp only [RowMethod.check,eq_sharedTerminal] at pay
      exact archived_terminal_sound .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells pay lo hi
    | smooth=>
      simp only [RowMethod.check,eq_sharedRawTerminal] at pay
      exact raw_terminal_sound (.centered [0,1,2]) r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells pay lo hi
end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.shared_table_rows
