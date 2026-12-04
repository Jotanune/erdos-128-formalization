import Main_ForestArchiveFamilyTail
import Main_ForestJointDecode
namespace SparseHalfSuite.Cuts.Archive
open Forest DirectPanels DirectPanels.DegreeTape

def ordinaryBook (s : String) (n : ℕ) (h : jointTableCheck s n=true) : Array CertifiedBox :=
  match eqn : readJoints s with
  | none => #[]
  | some rows => certifiedRows rows JointRecord.region (by
    intro r member T lo hi
    obtain ⟨rs,read,_,law⟩:=decoded_joint_table h lo hi
    rw [eqn] at read
    cases read
    exact joint_box_mixed (law r member))

def oneJoint (b : OuterRecord)
    (h : ∀ {T : ℚ}, bandBottom≤T→T≤bandTop→JointBox (T:ℝ) b.box) : Array CertifiedBox :=
  #[⟨b,fun l u=>joint_box_mixed (h l u)⟩]
end SparseHalfSuite.Cuts.Archive
#print axioms SparseHalfSuite.Cuts.Archive.ordinaryBook
#print axioms SparseHalfSuite.Cuts.Archive.oneJoint
