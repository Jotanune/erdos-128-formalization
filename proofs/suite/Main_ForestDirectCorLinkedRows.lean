import Main_ForestDirectCorLinked
import Main_ForestSharedRows
namespace SparseHalfSuite.Cuts.DirectPanels.Correlated
open Forest ForestArithmetic NeighbourExpressions DegreeTape

def readJointBook (s : String) : Option (List JointRecord):=
  if s="" then some [] else readJoints s

def verifiedJointBook (method : RowMethod) (s : String) (size : ℕ):Bool:=
  match readJointBook s with
  | none=>false
  | some rs=>decide (rs.length=size) && rs.all method.check

theorem joint_book_physical (method : RowMethod) (s : String) (n : ℕ)
    (test : verifiedJointBook method s n=true) {rs : List JointRecord} (read : readJointBook s=some rs)
    {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):
    ∀ b∈rs.map JointRecord.region,MixedBox (T:ℝ) b.box:=by
  intro b mem
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
  have certified : rs.all method.check=true :=
    (show rs.length=n ∧ rs.all method.check=true by simpa [verifiedJointBook,read] using test).2
  have good:=List.all_eq_true.mp certified r hr
  apply joint_box_mixed
  cases method with
  | plain=>
    simp only [RowMethod.check,eq_sharedTerminal] at good
    exact archived_terminal_sound .cached r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells good lo hi
  | smooth=>
    simp only [RowMethod.check,eq_sharedRawTerminal] at good
    exact raw_terminal_sound (.centered [0,1,2]) r.region r.energy r.left r.right r.fixed r.residual r.absolute r.cells good lo hi

def linkedTest (direct smooth chain : String):Bool:=
  match readJointBook direct,readJointBook smooth,readLinked chain with
  | some a,some b,some (box,t)=>t.check ((a++b).map JointRecord.region) box
  | _,_,_=>false

theorem linked_row_terminal (direct smooth chain : String) (n m : ℕ)
    (a : verifiedJointBook .plain direct n=true) (b : verifiedJointBook .smooth smooth m=true)
    (good : linkedTest direct smooth chain=true) {box : OuterRecord} {t : LinkedTree}
    (read : readLinked chain=some (box,t)) {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop):
    MixedBox (T:ℝ) box.box:=by
  cases p : readJointBook direct with
  | none=>simp [linkedTest,p] at good
  | some plain=>
    cases q : readJointBook smooth with
    | none=>simp [linkedTest,p,q] at good
    | some raw=>
      have check:= (show t.check ((plain++raw).map JointRecord.region) box=true by
        simpa [linkedTest,p,q,read] using good)
      apply linked_tree_sound _ _ _ check lo hi
      intro c member
      simp only [List.map_append,List.mem_append] at member
      rcases member with left|right
      · exact joint_book_physical .plain direct n a p lo hi c left
      · exact joint_book_physical .smooth smooth m b q lo hi c right
end SparseHalfSuite.Cuts.DirectPanels.Correlated
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.joint_book_physical
#print axioms SparseHalfSuite.Cuts.DirectPanels.Correlated.linked_row_terminal
