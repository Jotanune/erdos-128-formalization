import Main_ForestFrozenTable
import Main_ForestDirectCorShelves
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open DegreeTape Forest Archive

/-- Each reference retains the physical law attached to its own decoded region. -/
theorem frozen_shelf_law {strong : Bool} {s : String} {n : ℕ} (ok : frozenTable strong s n=true)
    {rows : List JointRecord} (rd : readJoints s=some rows) {r : JointRecord} (hr : r∈rows)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):MixedBox (T:ℝ) r.region.box :=
  joint_box_mixed (frozen_table_terminal ok rd hr lo hi)

def frozenShelf (strong : Bool) (s : String) (n : ℕ) (ok : frozenTable strong s n=true):Array CertifiedBox :=
  match h : readJoints s with
  | none=>#[]
  | some rs=>(rs.attach.map (fun v=>(⟨v.val.region,by
      intro T lo hi
      exact frozen_shelf_law ok h v.property lo hi⟩ : CertifiedBox))).toArray

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.frozen_shelf_law
