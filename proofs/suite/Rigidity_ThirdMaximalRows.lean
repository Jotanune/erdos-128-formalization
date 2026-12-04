import Rigidity_ThirdBinary
import Rigidity_KernelIndependentPiece
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Every maximum measurable independent set dominates almost every point
outside it with positive neighbour mass. -/
theorem maximum_set_dominates (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) {B : Set X}
    (ind : stableSet μ W B) (size : μ.real B=kernelAlpha μ W) :
    ∀ᵐ x ∂μ,x∉B → 0<degree (μ.restrict B) W x := by
  let d := degree (μ.restrict B) W
  let Z := Bᶜ ∩ {x | d x≤0}
  have zm : MeasurableSet Z := ind.1.compl.inter (measurableSet_le (measurable_degree _ wm) measurable_const)
  have no : noEdges μ W Z B := by
    apply (noEdges_sections μ wm zm ind.1).mpr
    apply Eventually.of_forall;intro x
    by_cases inside : x∈Z
    · have eq : (∫ y in B,W (x,y) ∂μ)=0 := le_antisymm inside.2 (integral_nonneg (fun _=>(wb _).1))
      have z := (integral_eq_zero_iff_of_nonneg (fun y=>(wb (x,y)).1)
        (bounded_integrable (μ.restrict B) (wm.comp measurable_prodMk_left) (fun y=>wb (x,y)))).mp eq
      change ∀ᵐ y ∂μ.restrict B,W (x,y)=0 at z
      rw [ae_restrict_iff' ind.1] at z
      exact z.mono fun y p _ b=>(p b).le.not_gt
    · exact Eventually.of_forall fun _ contra=>False.elim (inside contra)
  have null : μ Z=0 := by
    by_contra h
    obtain ⟨E,sub,good,pos⟩ := positive_independent_piece μ wm wb triangle ⟨Z,zm⟩ (ENNReal.toReal_pos h (measure_ne_top μ _))
    have eb : noEdges μ W E.val B := no.mono fun _ facts he hb=>facts (sub he) hb
    have self {S : Set X} (st : stableSet μ W S) : noEdges μ W S S := st.2.mono fun _ z l r=>(z l r).le.not_gt
    have enlarged := independent_union μ (fun p=>(wb p).1) ind.1 good.1 (self ind) (noEdges_swap μ sy eb) eb (self good)
    have bound := independent_le_alpha μ enlarged
    have dis : Disjoint B E.val := disjoint_left.mpr fun _ hb he=>(sub he).1 hb
    rw [measureReal_union dis E.property,size] at bound
    linarith
  have off : ∀ᵐ x ∂μ,x∉Z := by simpa [ae_iff] using null
  exact off.mono fun x h hb=>lt_of_not_ge (fun zero=>h ⟨hb,zero⟩)

theorem maximal_row_neighbours (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ),W p=W p.swap)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (regular : ∀ᵐ x ∂μ,degree μ W x=kernelAlpha μ W) :
    ∀ᵐ x ∂μ,∀ᵐ y ∂μ,W (x,y)=0 → 0<degree (μ.restrict (neighbours W x)) W y := by
  filter_upwards [(independence_degree_saturation μ wm wb triangle regular).1] with x row
  exact (maximum_set_dominates μ wm wb sy triangle row.1 row.2).mono fun y dom nonedge=>
    dom (fun edge=>(show 0<W (x,y) from edge).ne' nonedge)
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.maximum_set_dominates
#print axioms SparseHalfSuite.Graphon.maximal_row_neighbours
