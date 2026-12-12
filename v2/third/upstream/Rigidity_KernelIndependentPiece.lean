import Rigidity_KernelSubmass
import Rigidity_KernelNeighbourRows

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem stable_subset (μ : Measure X) {W : X × X → ℝ} {S T : Set X} (s : stableSet μ W S)
    (t : MeasurableSet T) (sub : T ⊆ S) : stableSet μ W T :=
  ⟨t,s.2.mono fun _ h a b => h (sub a) (sub b)⟩

theorem positive_independent_piece (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (D : MeasSet X) (pos : 0<μ.real D.val) :
    ∃ E : MeasSet X,E.val ⊆ D.val ∧ stableSet μ W E.val ∧ 0<μ.real E.val := by
  by_contra! no
  have stable : stableSet μ W D.val := by
    refine ⟨D.property,?_⟩
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · filter_upwards [neighbours_stable μ hm hw ht] with x nx
      let S : MeasSet X := ⟨D.val ∩ neighbours W x,D.property.inter nx.1⟩
      have z := no S inter_subset_left (stable_subset μ nx S.property inter_subset_right)
      have null : μ S.val = 0 := by
        by_contra h;exact (not_lt.mpr z) (ENNReal.toReal_pos h (measure_ne_top _ _))
      have off : ∀ᵐ y ∂μ,y ∉ S.val := by simpa [ae_iff] using null
      filter_upwards [off] with y n
      intro _ yd
      exact le_antisymm (not_lt.mp (fun h => n ⟨yd,h⟩)) (hw _).1
    · have eq : {p : X × X | p.1 ∈ D.val → p.2 ∈ D.val → W p=0} =
          (D.val ×ˢ D.val)ᶜ ∪ {p | W p=0} := by ext p;simp;tauto
      rw [eq];exact (D.property.prod D.property).compl.union (measurableSet_eq_fun hm measurable_const)
  exact (not_lt.mpr (no D Subset.rfl stable)) pos

theorem small_independent_piece (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (carve : exactSubmass μ) (D : MeasSet X) (pos : 0<μ.real D.val) {h : ℝ} (h0 : 0<h) :
    ∃ E : MeasSet X,E.val ⊆ D.val ∧ stableSet μ W E.val ∧ 0<μ.real E.val ∧ μ.real E.val≤h := by
  obtain ⟨S,sub,stable,positive⟩ := positive_independent_piece μ hm hw ht D pos
  obtain ⟨E,es,sz⟩ := carve S (min (μ.real S.val) h) ⟨le_of_lt (lt_min positive h0),min_le_left ..⟩
  exact ⟨E,es.trans sub,stable_subset μ stable E.property es,sz ▸ lt_min positive h0,sz ▸ min_le_right ..⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.stable_subset
#print axioms SparseHalfSuite.Graphon.positive_independent_piece
#print axioms SparseHalfSuite.Graphon.small_independent_piece

