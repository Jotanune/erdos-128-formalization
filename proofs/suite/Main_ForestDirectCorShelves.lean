import Main_ForestDirectCorPricedBook
import Main_ForestArchiveRegistry
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions DegreeTape Archive

/-- A numerical book contributes a physical law at the very region present
in the checked payload. Proofs in the array are erased by native evaluation. -/
def jointShelf (kind : RowMethod) (s : String) (n : ℕ) (passed : verifiedJointBook kind s n=true):
    Array CertifiedBox :=
  match h : readJointBook s with
  | none=>#[]
  | some rows=>(rows.attach.map (fun entry=>(⟨entry.val.region,by
      intro T lo hi
      exact joint_book_physical kind s n passed h lo hi _ (List.mem_map.mpr ⟨entry.val,entry.property,rfl⟩)⟩ : CertifiedBox))).toArray

def shelfRegions (shelf : Array CertifiedBox):List OuterRecord:=shelf.toList.map CertifiedBox.region
def readLinkedTable (s : String):=(s.splitOn "#").mapM readLinked

def linkedLayout (r : List OuterRecord) (s : String) (n : ℕ):Bool:=
  match readLinkedTable s with
  | none=>false
  | some rows=>decide (rows.length=n) && rows.all (fun e=>e.2.check r e.1)

theorem shelf_layout_law (shelf : Array CertifiedBox) (s : String) (n : ℕ)
    (accepted : linkedLayout (shelfRegions shelf) s n=true) {rows : List (OuterRecord × LinkedTree)}
    (decoded : readLinkedTable s=some rows) {row : OuterRecord × LinkedTree} (member : row∈rows)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):MixedBox (T:ℝ) row.1.box:=by
  have checked:= (show rows.length=n ∧ rows.all (fun e=>e.2.check (shelfRegions shelf) e.1)=true by
    simpa [linkedLayout,decoded] using accepted).2
  apply linked_tree_sound _ _ _ (List.all_eq_true.mp checked row member) lo hi
  intro b mem
  obtain ⟨c,_,rfl⟩:=List.mem_map.mp mem
  exact c.law lo hi

def linkedShelf (shelf : Array CertifiedBox) (s : String) (n : ℕ)
    (checked : linkedLayout (shelfRegions shelf) s n=true):Array CertifiedBox:=
  match h : readLinkedTable s with
  | none=>#[]
  | some rows=>(rows.attach.map (fun e=>(⟨e.val.1,by
      intro T lo hi
      exact shelf_layout_law shelf s n checked h e.property lo hi⟩ : CertifiedBox))).toArray

end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.shelf_layout_law
