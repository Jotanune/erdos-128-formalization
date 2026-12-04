import Main_ForestDirectCorTerminal
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest
def accepts (r : DirectRow) := terminalCheck r.region r.panel r.moment r.pieces

def checkTable (s : String) (size : ℕ):Bool:=
  match readDirectTable s with
  | none=>false
  | some rows=>decide (rows.length=size) && rows.all accepts

theorem decoded_rows {s : String} {size : ℕ} (h : checkTable s size=true):
    ∃ rows,readDirectTable s=some rows ∧ rows.length=size ∧ rows.all accepts=true:=by
  cases a:readDirectTable s with
  | none=>simp [checkTable,a] at h
  | some rows=>exact ⟨rows,rfl,by simpa [checkTable,a] using h⟩

theorem checked_coverage {s : String} {size : ℕ} (h : checkTable s size=true)
    {rows : List DirectRow} (data : readDirectTable s=some rows) {r : DirectRow} (used : r∈rows)
    {box : Box} (nested : BoxWithin box r.region.box) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):
    JointBox (T:ℝ) box:=by
  obtain ⟨records,read,_,ok⟩:=decoded_rows h
  rw [data] at read
  cases read
  have terminal:=direct_panel_terminal r.region r.panel r.moment r.pieces (List.all_eq_true.mp ok r used) lo hi
  intro x z i L point outer pure
  exact terminal x z i L (inherits_box nested point) outer pure

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.decoded_rows
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.checked_coverage
