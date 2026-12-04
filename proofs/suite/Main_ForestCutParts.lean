import Main_ForestCutTransport
import Main_ForestBlockFields
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem first_shore_image (S : Finset I) :
    let e := Equiv.sumCompl (fun i=>i∈S)
    firstShore.map e.toEmbedding=S := by
  intro e;ext i;constructor
  · intro hi
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hi
    cases z with
    | inl a => exact a.property
    | inr b => simp [firstShore] at hz
  · intro hi
    exact mem_map.mpr ⟨.inl ⟨i,hi⟩,by simp [firstShore],rfl⟩

theorem physical_relabel_cut (A : M I) (w : V I) (S : Finset I)
    (minimum : ∀ U,insideCost A w S ≤ insideCost A w U) :
    let e := Equiv.sumCompl (fun i=>i∈S)
    let B i j := A (e i) (e j)
    (∀ U,insideCost B (w ∘ e) firstShore ≤ insideCost B (w ∘ e) U) ∧
    insideCost B (w ∘ e) firstShore=insideCost A w S ∧
    ∀ z,row B (w ∘ e) z=row A w (e z) := by
  intro e B
  have eq := (relabel_cut e A w firstShore).trans (congrArg (insideCost A w) (first_shore_image S))
  refine ⟨fun U=>eq.trans_le ((minimum _).trans_eq (relabel_cut e A w U).symm),eq,?_⟩
  intro z;exact e.sum_comp (fun i=>A (e z) i*w i)

omit [Fintype I] [DecidableEq I] in
theorem boolean_adjacency (A : M I) (tf : R4Sphere.TF A) :
    let E := fun i j=>A i j=1
    Symmetric E ∧ Irreflexive E ∧ TriangleFree E ∧ @matrixOf I E (Classical.decRel E)=A := by
  classical
  intro E
  refine ⟨fun {i j} h=>(tf.symmetry i j).symm.trans h,fun i h=>?_,fun i j k ij jk ki=>?_,?_⟩
  · exact zero_ne_one ((tf.diagonal i).symm.trans h)
  · have zero := tf.triangle i j k;change A i j=1 at ij;change A j k=1 at jk;change A k i=1 at ki
    rw [ij,jk,ki] at zero;norm_num at zero
  · funext i j;rcases tf.entries i j with z|o
    · simp [matrixOf,E,z]
    · simp [matrixOf,E,o]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.first_shore_image
#print axioms SparseHalfSuite.Cuts.physical_relabel_cut
#print axioms SparseHalfSuite.Cuts.boolean_adjacency
