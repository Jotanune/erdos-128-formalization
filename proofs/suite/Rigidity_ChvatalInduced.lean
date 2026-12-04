import Rigidity_ChvatalOccurrence
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
open Minimum PathStructure DegreeReduction
noncomputable section

theorem four_sets_maximal : ∀ i j,j∈pattern i ∨ ¬Disjoint (pattern i) (near j) := by decide +kernel

theorem independent_card (S : Finset (Fin 12)) (ind : ∀ j∈S,Disjoint S (near j)) : S.card≤4 := by
  by_contra! h
  obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq (le_of_lt h)
  have legal : T∈Graphon.patternCandidates near := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,fun j hj=>(ind j (sub hj)).mono_left sub⟩
  obtain ⟨i,_,eq⟩:=mem_image.mp (full_catalogue legal)
  have back : S⊆T := by
    intro j hj
    rcases four_sets_maximal i j with yes|no
    · exact eq ▸ yes
    · exact False.elim (no (eq ▸ (ind j hj).mono_left sub))
  have bound:=Finset.card_le_card back
  omega

/-- An induced Chvátal witness in an exactly regular triangle-free graph automatically
saturates the four-index condition at every positive site. -/
theorem induced_cost {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (t : Fin 12→I)
    (labelled : ∀ i j,j∈near i ↔ E (t i) (t j))
    (w : V I) (law : capacities w) (positive : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3) :
    beta (matrixOf E) w≤23/1152 := by
  apply occurrence_bound sy tf t labelled _ w law positive (fun i=>(reg i).ge)
  apply Graphon.occurrence_saturation w law positive reg (by decide : Fintype.card (Fin 12)=3*4)
  intro x;apply independent_card
  intro i hi;apply Finset.disjoint_left.mpr
  intro j hj nj
  exact tf (t i) (t j) x ((labelled i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.four_sets_maximal
#print axioms SparseHalfSuite.ChvatalModel.Supports.independent_card
#print axioms SparseHalfSuite.ChvatalModel.Supports.induced_cost

