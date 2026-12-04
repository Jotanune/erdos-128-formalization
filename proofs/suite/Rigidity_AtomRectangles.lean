import Rigidity_ScoreAtom
import Rigidity_ColourPurchase
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem saturated_rectangle (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) {S T : Set X} (sm : MeasurableSet S) (tm : MeasurableSet T) :
    (rectangleBill μ W S T=0 → rectangleValue μ W S T 0) ∧
    (rectangleBill μ W S T=μ.real S*μ.real T → rectangleValue μ W S T 1) := by
  let ν:=(μ.prod μ).restrict (S ×ˢ T)
  have read (k : ℝ) (eq : W=ᵐ[ν] fun _=>k) : rectangleValue μ W S T k := by
    have rows:=(ae_restrict_iff' (sm.prod tm)).mp eq
    exact rows.mono fun _ v s t=>v ⟨s,t⟩
  have int:=bounded_integrable ν wm wb
  constructor
  · intro price
    exact read 0 ((integral_eq_zero_iff_of_nonneg (fun p=>(wb p).1) int).mp price)
  · intro price
    have cap : (∫ p,W p ∂ν)=∫ _,(1:ℝ) ∂ν := by
      simpa [ν,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,measureReal_prod_prod] using price
    exact read 1 ((integral_eq_iff_of_ae_le int (integrable_const _) (Eventually.of_forall fun p=>(wb p).2)).mp cap)

theorem rectangle_union_right (μ : Measure X) [IsFiniteMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (S : Set X) {T U : Set X} (sep : Disjoint T U) (um : MeasurableSet U) :
    rectangleBill μ W S (T∪U)=rectangleBill μ W S T+rectangleBill μ W S U := by
  rw [rectangle_reverse μ sy,rectangle_union_left μ wm wb sep um,rectangle_reverse μ sy S T,rectangle_reverse μ sy S U]

/-- With both marginals equal to one half, an empty quarter of a square fixes
the other three quarters, up to null sets. -/
theorem atom_square (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) {B₀ B₁ C₀ C₁ : Set X}
    (bm : MeasurableSet B₀) (bn : MeasurableSet B₁) (cm : MeasurableSet C₀) (cn : MeasurableSet C₁)
    (bd : Disjoint B₀ B₁) (cd : Disjoint C₀ C₁) {a : ℝ}
    (b0 : μ.real B₀=a) (b1 : μ.real B₁=a) (c0 : μ.real C₀=a) (c1 : μ.real C₁=a)
    (br : ∀ᵐ x ∂μ,x∈B₀∪B₁ → degree (μ.restrict (C₀∪C₁)) W x=a)
    (cr : ∀ᵐ x ∂μ,x∈C₀∪C₁ → degree (μ.restrict (B₀∪B₁)) W x=a)
    (empty : rectangleValue μ W B₀ C₀ 0) :
    rectangleValue μ W B₀ C₁ 1 ∧ rectangleValue μ W B₁ C₀ 1 ∧ rectangleValue μ W B₁ C₁ 0 := by
  have z:=rectangle_bill_from_value μ wm wb bm cm empty
  rw [mul_zero,mul_zero] at z
  have r₀:=rectangle_bill_constant μ wm wb bm (br.mono fun _ h h₀=>h (Or.inl h₀))
  have r₁:=rectangle_bill_constant μ wm wb bn (br.mono fun _ h h₁=>h (Or.inr h₁))
  have s₀:=rectangle_bill_constant μ wm wb cm (cr.mono fun _ h h₀=>h (Or.inl h₀))
  rw [rectangle_union_right μ wm wb sy _ cd cn,z,zero_add,b0] at r₀
  rw [rectangle_union_right μ wm wb sy _ cd cn,b1] at r₁
  rw [rectangle_reverse μ sy (B₀∪B₁) C₀,rectangle_union_left μ wm wb bd bn,z,zero_add,c0] at s₀
  refine ⟨(saturated_rectangle μ wm wb bm cn).2 (by rw [r₀,b0,c1]),
    (saturated_rectangle μ wm wb bn cm).2 (by rw [s₀,b1,c0]),(saturated_rectangle μ wm wb bn cn).1 ?_⟩
  linarith only [s₀,r₁]
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_rectangle
#print axioms SparseHalfSuite.Graphon.rectangle_union_right
#print axioms SparseHalfSuite.Graphon.atom_square
