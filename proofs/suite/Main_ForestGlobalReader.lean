import Main_ForestMixedReader
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows Forest
noncomputable section

def JointBox (T : ℝ) (box : Box) : Prop :=
  ∀ x z i L,InBox (coord4 x z i L) box → ForestOuter T x z i L → PureOuter T x z →
    let y := 1-x
    let j := shoreJ T x z
    JointGridCover x y T (2*j/y^2) (i-j) L (i+x*y*L)

theorem forest_leaf_mono {Label : Type} {P Q : Box→Label→Prop} (tree : Partition Label) (b : Box)
    (map : ∀ cell l,P cell l → Q cell l) (all : AllLeaves P b tree) : AllLeaves Q b tree := by
  induction tree generalizing b with
  | leaf l=>exact map _ l all
  | split j c left right il ih=>exact ⟨il _ all.1,ih _ all.2⟩

theorem joint_box_mixed {T : ℝ} {box : Box} (h : JointBox T box) : MixedBox T box :=
  fun x z i L hit outer pure _=>h x z i L hit outer pure

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- A numerical cover of the two roots can be consumed without any
graph-theoretic hypothesis at the leaves. This formulation concerns a
cover using the joint-moment tests; it does not assert that every
inherited leaf of the archived mixed forest was closed by those tests. -/
theorem joint_forest_positive (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℝ} (floor : 4899/200000≤T) {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>JointBox T box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w<T := by
  apply mixed_forest_positive sy ir tf hw positive bcl low high floor trees
  exact fun b=>forest_leaf_mono _ _ (fun _ _=>joint_box_mixed) (checked b)

theorem joint_forest_closed_simplex (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℝ} (floor : 4899/200000≤T) {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>JointBox T box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w<T := by
  apply mixed_forest_closed_simplex sy ir tf hw bcl low high floor trees
  exact fun b=>forest_leaf_mono _ _ (fun _ _=>joint_box_mixed) (checked b)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.joint_forest_positive
#print axioms SparseHalfSuite.Cuts.joint_forest_closed_simplex

#print axioms SparseHalfSuite.Cuts.forest_leaf_mono
#print axioms SparseHalfSuite.Cuts.joint_box_mixed
