import Inertia_TransportHall
open Finset R3Spectral
namespace SparseHalfSuite.Minimum
open PathStructure DegreeReduction Transport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem minimum_transport (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (minOrder : MinimalOrder (Fintype.card I)) {w : V I} (hw : capacities w) (positive : ∀ i,0<w i)
    (bad : 1/50<beta (matrixOf E) w) :
    ∃ μ : I→I→ℝ,(∀ i j,0≤μ i j) ∧ (∀ i j,μ i j=μ j i) ∧
      (∀ i j,¬E i j → μ i j=0) ∧ ∀ i,(∑ j,μ i j)=w i := by
  classical
  have hall (S : Finset I) : (∑ j∈S,w j)≤∑ i∈suppliers E S,w i := by
    have same : suppliers E S=neighbours E S := by
      ext k;simp only [suppliers,neighbours,mem_filter,mem_univ,true_and]
      exact ⟨fun ⟨j,s,e⟩=>⟨j,s,sy e⟩,fun ⟨j,s,e⟩=>⟨j,s,sy e⟩⟩
    rw [same];exact weighted_hall sy ir tf minOrder hw positive bad S
  apply symmetric_real_transport sy w hw.1 _ hall
  intro i
  by_contra! no
  have empty : suppliers E {i}=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr;intro j hj
    obtain ⟨k,hi,e⟩:=(mem_filter.mp hj).2
    exact no j (mem_singleton.mp hi ▸ sy e)
  have impossible:=hall {i};rw [empty] at impossible;simp only [sum_empty,sum_singleton] at impossible
  exact (not_le_of_gt (positive i)) impossible
end
end SparseHalfSuite.Minimum
#print axioms SparseHalfSuite.Minimum.minimum_transport

