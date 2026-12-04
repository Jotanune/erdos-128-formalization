import Main_ForestDirectTerminal
import Main_ForestMixedCertificates
namespace SparseHalfSuite.Cuts.DirectPanels
open Forest
structure DirectRow where
  region : OuterRecord
  panel : PanelParameters
  moment : MomentWitness
  pieces : ℕ

def DirectRow.check (r : DirectRow) := terminalCheck r.region r.panel r.moment r.pieces

/-- A table is checked on its enclosing boxes. The child may be a strict subset
of its enclosing box in any of the four physical cut coordinates. -/
theorem direct_row_covers {rows : List DirectRow} (tested : rows.all DirectRow.check=true)
    {r : DirectRow} (member : r∈rows) {box : Box} (inside : BoxWithin box r.region.box)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) box := by
  have good:=direct_panel_terminal r.region r.panel r.moment r.pieces
    (List.all_eq_true.mp tested r member) lo hi
  intro x z i L point outer pure
  exact good x z i L (inherits_box inside point) outer pure
end SparseHalfSuite.Cuts.DirectPanels
#print axioms SparseHalfSuite.Cuts.DirectPanels.direct_row_covers
