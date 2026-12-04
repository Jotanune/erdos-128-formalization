import Rigidity_PatternRefinement
import Rigidity_KernelRecolour
open MeasureTheory Set Finset Filter R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Delete zero-measure cells, assigning their null union to a single live
cell. This preserves the kernel on the product probability space. -/
theorem BinaryStep.live_model (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (S : BinaryStep μ W) : ∃ T : BinaryStep μ W,∀ i,0<μ (block T.tag i) := by
  classical
  let L:={i : S.Sites // 0<partMass μ S.tag i}
  have lives:=positive_block_ae μ S.tag
  obtain ⟨x₀,h₀⟩:=lives.exists
  let base : L:=⟨S.tag x₀,h₀⟩
  let send (i : S.Sites) : L:=if h : 0<partMass μ S.tag i then ⟨i,h⟩ else base
  let c:=send ∘ S.tag
  have ae : ∀ᵐ x ∂μ,(c x).val=S.tag x := lives.mono fun x h=>by simp [c,send,h]
  have meas (j : L) : MeasurableSet (block c j) := by
    letI : MeasurableSpace S.Sites:=⊤
    letI : MeasurableSpace L:=⊤
    have old : Measurable S.tag:=measurable_to_countable' S.measurableBlock
    exact ((measurable_of_countable send).comp old) (measurableSet_singleton j)
  let T : BinaryStep μ W := {
    Sites:=L, tag:=c, measurableBlock:=meas
    adj:=fun i j=>S.adj i.val j.val
    model:=by
      filter_upwards [S.model,Measure.quasiMeasurePreserving_fst.ae ae,Measure.quasiMeasurePreserving_snd.ae ae] with p eq a b
      rw [a,b];exact eq}
  refine ⟨T,?_⟩;intro i
  have eq : block c i =ᵐ[μ] block S.tag i.val := by
    filter_upwards [ae] with x hx;apply propext
    change c x=i ↔ S.tag x=i.val;rw [Subtype.ext_iff,hx]
  have pos : 0<μ.real (block c i) := (measureReal_congr eq).symm ▸ i.property
  exact pos_iff_ne_zero.mpr fun h=>(ne_of_gt pos) ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr h)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.BinaryStep.live_model
