import Main_ForestOuterAccepted
import Main_ForestPureAccepted
import Main_ForestNeighbourAccepted
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows Forest NeighbourExpressions
noncomputable section

def BoxWithin (small big : Box) : Prop :=
  ∀ j,big.lower j≤small.lower j ∧ small.upper j≤big.upper j

theorem inherits_box {small big : Box} (within : BoxWithin small big) {p : Point} (hit : InBox p small) :
    InBox p big := by
  intro j
  have lo : (big.lower j:ℝ)≤small.lower j := by exact_mod_cast (within j).1
  have hi : (small.upper j:ℝ)≤big.upper j := by exact_mod_cast (within j).2
  exact ⟨lo.trans (hit j).1,(hit j).2.trans hi⟩

/-- This predicate has no graph parameter. Its first three branches refer to
the literal rational interval tables and allow a leaf to inherit a larger
verified box. The remaining branch is a numerical cover of the site grid. -/
def recordedTerminal (leaf : Box) : Prop :=
  (∃ b∈ForestOuterAccepted.records,BoxWithin leaf b.box) ∨
  (∃ b∈ForestPureAccepted.records,BoxWithin leaf b.box) ∨
  (∃ b w,(b,w)∈ForestNeighbourAccepted.records ∧ BoxWithin leaf b.box) ∨
  JointBox (49/2000) leaf

theorem recorded_terminal_sound {leaf : Box} (h : recordedTerminal leaf) : MixedBox (49/2000) leaf := by
  rcases h with out|pure|neigh|joint
  · obtain ⟨b,mem,inc⟩:=out
    intro x z i L hit phys _ _
    exact False.elim (ForestOuterAccepted.physical_exclusion b mem (inherits_box inc hit) phys)
  · obtain ⟨b,mem,inc⟩:=pure
    intro x z i L hit phys necessary _
    exact False.elim (ForestPureAccepted.physical_exclusion b mem (inherits_box inc hit) phys necessary)
  · obtain ⟨b,w,mem,inc⟩:=neigh
    intro x z i L hit phys _ necessary
    exact False.elim (ForestNeighbourAccepted.physical_exclusion b w mem (inherits_box inc hit) phys necessary)
  · exact joint_box_mixed joint

theorem recorded_forest {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>recordedTerminal box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w<49/2000 := by
  apply mixed_forest_closed_simplex sy ir tf hw bcl low high (by norm_num) trees
  exact fun b=>forest_leaf_mono _ _ (fun _ _=>recorded_terminal_sound) (checked b)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.inherits_box
#print axioms SparseHalfSuite.Cuts.recorded_terminal_sound
#print axioms SparseHalfSuite.Cuts.recorded_forest

