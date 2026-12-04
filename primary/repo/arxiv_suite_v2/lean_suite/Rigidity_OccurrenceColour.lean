import Rigidity_OccurrenceClass
import Rigidity_PatternFiniteQuotient
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure DegreeReduction
noncomputable section
abbrev Pattern12 := Finset (Fin 12)
def patternCandidates (N : Fin 12→Pattern12) : Finset Pattern12 :=
  (Finset.univ.powersetCard 4).filter (fun S=>∀ i∈S,Disjoint S (N i))
def ColourTableValid (N : Fin 12→Pattern12) (F : Fin 3→Finset Pattern12) : Prop :=
  patternCandidates N⊆(F 0∪F 1∪F 2) ∧ ∀ k,∀ S∈F k,∀ T∈F k,¬Disjoint S T
instance (N : Fin 12→Pattern12) (F : Fin 3→Finset Pattern12) : Decidable (ColourTableValid N F) := by
  unfold ColourTableValid;infer_instance

/-- Compose a colouring of the disjointness graph on its actual independent
four-patterns with the occurrence map of the original graph. -/
theorem occurrence_colouring {I : Type} {E : I→I→Prop} [DecidableRel E]
    (sy : Symmetric E) (tf : TriangleFree E) (t : Fin 12→I)
    (N : Fin 12→Pattern12) (labelled : ∀ i j,j∈N i ↔ E (t i) (t j))
    (exactly : ∀ x,(univ.filter (fun j=>E (t j) x)).card=4)
    (F : Fin 3→Finset Pattern12) (valid : ColourTableValid N F) :
    ∃ c : I→Fin 3,∀ x y,c x=c y → ¬E x y := by
  let S (x : I):=univ.filter (fun j=>E (t j) x)
  have legal x : S x∈patternCandidates N := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,exactly x⟩,?_⟩
    intro i hi;apply Finset.disjoint_left.mpr
    intro j hj nj;exact tf (t i) (t j) x ((labelled i j).mp nj) (mem_filter.mp hj).2 (sy (mem_filter.mp hi).2)
  have place x : ∃ k,S x∈F k := by
    have h:=valid.1 (legal x)
    rcases mem_union.mp h with ab|z
    · rcases mem_union.mp ab with a|b
      · exact ⟨0,a⟩
      · exact ⟨1,b⟩
    · exact ⟨2,z⟩
  choose c validAt using place
  refine ⟨c,?_⟩
  intro x y eq edge
  apply valid.2 (c x) _ (validAt x) _ (eq ▸ validAt y)
  apply Finset.disjoint_left.mpr
  intro j u v;exact tf (t j) x y (mem_filter.mp u).2 edge (sy (mem_filter.mp v).2)

variable {X : Type} [MeasurableSpace X]

theorem BinaryStep.coloured_cost (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Set.Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ t,triangleTerm W t ∂((μ.prod μ).prod μ)=0)
    (reg : ∀ᵐ x ∂μ,degree μ W x=1/3) (alpha : kernelAlpha μ W=1/3)
    (S : BinaryStep μ W) (c : S.Sites→Fin 3) (colour : ∀ i j,c i=c j → S.adj i j≠true) :
    kernelBeta μ W≤1/54 := by
  letI : MeasurableSpace S.Sites:=⊤
  have sm : Measurable S.tag:=measurable_to_countable' S.measurableBlock
  apply regular_three_colour_half μ wm wb sy triangle (c∘S.tag) _ alpha reg
  intro k
  refine ⟨((measurable_of_countable c).comp sm) (measurableSet_singleton k),?_⟩
  filter_upwards [S.model] with p model
  intro hx hy
  change c (S.tag p.1)=k at hx;change c (S.tag p.2)=k at hy
  simpa only [if_neg (colour _ _ (hx.trans hy.symm))] using model
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.occurrence_colouring
#print axioms SparseHalfSuite.Graphon.BinaryStep.coloured_cost
