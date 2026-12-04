import Rigidity_FoldedCube
open Finset
namespace SparseHalfSuite.FiveNeighbours
noncomputable section

def clebsch (i j : Fin 16) : Prop := FiniteCheck.Clebsch.adjacent i j=true
instance : DecidableRel clebsch := fun i j=>inferInstanceAs (Decidable (FiniteCheck.Clebsch.adjacent i j=true))

theorem clebsch_neighbors : ∀ i,(neighbors clebsch i).card=5 := by decide

theorem rooted_isomorphism {I : Type} [DecidableEq I] [Fintype I] (E : I→I→Prop) [DecidableRel E]
    (H : Strong E) (order : Fintype.card I=16) (r : I) :
    ∃ φ : I ≃ Fin 16,∀ i j,E i j ↔ clebsch (φ i) (φ j) := by
  classical
  let S := neighbors E r
  have five : Fintype.card {i // i∈S}=5 := (Fintype.card_coe _).trans (H.degree r)
  let e := Fintype.equivFinOfCardEq five
  let label (i : I) : Fin 5 := if h : i∈S then e ⟨i,h⟩ else 0
  have unique : Set.InjOn label (↑(neighbors E r)) := by
    intro a ha b hb ab
    change a∈S at ha
    change b∈S at hb
    simp only [label,dif_pos ha,dif_pos hb] at ab
    exact congrArg Subtype.val (e.injective ab)
  let φ (i : I) := encode (bits E r label i)
  have size i : (bits E r label i).card≤2 := by rw [bits_count label unique H];split_ifs <;> decide
  have inj : Function.Injective φ := fun a b eq=>
    bits_injective label unique H (code_injective _ _ (size a) (size b) eq)
  have onto : Function.Surjective φ := by
    have eq : univ.image φ=univ := by
      apply Finset.eq_of_subset_of_card_le (subset_univ _)
      simp [Finset.card_image_of_injective _ inj,order]
    intro j
    obtain ⟨i,_,ij⟩ := mem_image.mp (show j∈univ.image φ by rw [eq];simp)
    exact ⟨i,ij⟩
  let F := Equiv.ofBijective φ ⟨inj,onto⟩
  have hom i j (ij : E i j) : clebsch (φ i) (φ j) :=
    (code_adjacency _ _ (size i) (size j)).mp (bits_adjacent label unique H ij)
  refine ⟨F,fun i j=>⟨hom _ _,fun h=>?_⟩⟩
  have subset : (neighbors E i).image φ ⊆ neighbors clebsch (φ i) := by
    intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_neighbors _).mpr (hom _ _ ((mem_neighbors _).mp hv))
  have same := Finset.eq_of_subset_of_card_le subset
    (by rw [clebsch_neighbors,Finset.card_image_of_injective _ inj,H.degree])
  have inside : φ j∈(neighbors E i).image φ := same ▸ (mem_neighbors _).mpr h
  obtain ⟨u,hu,uj⟩ := mem_image.mp inside
  exact (inj uj) ▸ (mem_neighbors E).mp hu

end
end SparseHalfSuite.FiveNeighbours
#print axioms SparseHalfSuite.FiveNeighbours.clebsch_neighbors
#print axioms SparseHalfSuite.FiveNeighbours.rooted_isomorphism
