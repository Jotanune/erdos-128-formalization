import Main_ForestNeighbourOuter
import Main_ForestOuterLedger
import Main_ForestPureOuter
import Main_ForestPositiveSupport
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows Forest
noncomputable section

def MixedBox (T : ℝ) (box : Box) : Prop :=
  ∀ x z i L,InBox (coord4 x z i L) box → ForestOuter T x z i L → PureOuter T x z → NeighbourOuter T x z i L →
    let y := 1-x
    let j := shoreJ T x z
    JointGridCover x y T (2*j/y^2) (i-j) L (i+x*y*L)

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

/-- The arithmetic input may mix direct or joint site grids with a failure
of any of three necessary outer inequalities. All four predicates are
computed on the same minimizing cut of the same hypothetical graph. -/
theorem mixed_forest_positive (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℝ} (floor : 4899/200000≤T) {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>MixedBox T box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w<T := by
  by_contra! bad
  obtain ⟨S,z,b,minimum,j,fit⟩:=forest_root_of_violator E sy ir tf hw Completion.discrete_completion_proved bcl floor bad
  let A := matrixOf E
  let x := value w S
  let y := 1-x
  let i := insideCost A w S
  let L := form A (shore w S) (shore w Sᶜ)/(x*y)
  change InBox (coord4 x z i L) (forestRoot b) at fit
  change energy A (shore w Sᶜ)=shoreJ T x z at j
  obtain ⟨xl,xh⟩:=root_shore_span fit
  obtain ⟨outer,P,a⟩:=outer_ledger sy ir tf hw S low high floor bad minimum xl xh j
  obtain ⟨box,_,inside,terminal⟩:=cover (trees b) _ (checked b) fit
  have xp : 0<x := by linarith only [xl]
  have yp : 1/2<y := by dsimp [y];linarith only [xh]
  have mx : (∑ k,shore w S k)=x := by simp [value,x,shore]
  have my : (∑ k,shore w Sᶜ k)=y := by
    have parts:=congrArg (fun v : V I=>∑ j,v j) (shore_decomposition w S)
    change (∑ k,(shore w S k+shore w Sᶜ k))=∑ j,w j at parts
    rw [sum_add_distrib,mx,hw.2] at parts;dsimp [y];linarith
  have pure := pure_outer_necessary A (Deletion.matrix_triangle E sy ir tf) hw S (by linarith only [floor]) yp mx j bad
  have neigh:=graph_neighbour_necessary A (Deletion.matrix_triangle E sy ir tf) hw S minimum (by linarith only [floor]) xp yp mx j bad
  have candidate := terminal x z i L inside outer pure neigh
  apply bad.not_gt
  apply graph_joint_leaf sy ir tf hw positive S minimum xp yp (by dsimp [y];ring) floor mx my
  change JointGridCover x y T (2*energy A (shore w Sᶜ)/y^2) (energy A (shore w S))
    ((energy A w-i)/(x*y)) (energy A w)
  change energy A w=i+x*y*L at P
  have cross : (energy A w-i)/(x*y)=L := by rw [P];field_simp
  rw [j,a,cross,P];exact candidate

theorem mixed_forest_closed_simplex (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w)
    (bcl : R4Rounding.LargeCut (2/47)) (low : DensityCut (Set.Iio (2486/10000)) (1/25))
    (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T : ℝ} (floor : 4899/200000≤T) {Label : Type} (trees : Bool→Partition Label)
    (checked : ∀ b,AllLeaves (fun box _=>MixedBox T box) (forestRoot b) (trees b)) :
    beta (matrixOf E) w<T := by
  classical
  let S := univ.filter (fun i=>0<w i)
  let e (i : {j // j∈S}) := i.val
  let F i j := E (e i) (e j)
  let π := w ∘ e
  obtain ⟨law,pos,eq⟩:=beta_positive_support (matrixOf E) hw
  change capacities π at law
  change ∀ i,0<π i at pos
  change beta (fun i j=>matrixOf E (e i) (e j)) π=beta (matrixOf E) w at eq
  have adj : matrixOf F=(fun i j=>matrixOf E (e i) (e j)) := by
    funext i j;by_cases h : F i j
    · simp [matrixOf,h,show E (e i) (e j) from h]
    · simp [matrixOf,h,show ¬E (e i) (e j) from h]
  rw [←eq,←adj]
  exact mixed_forest_positive (E:=F) (fun {_ _} h=>sy h) (fun i=>ir (e i))
    (fun i j k=>tf (e i) (e j) (e k)) law pos bcl low high floor trees checked
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.mixed_forest_positive
#print axioms SparseHalfSuite.Cuts.mixed_forest_closed_simplex
