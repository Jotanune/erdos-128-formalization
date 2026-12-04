import Rigidity_AtomOppositeRows
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem two_row_rectangles (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    {A B C : Set X} (am : MeasurableSet A) (bm : MeasurableSet B) (cm : MeasurableSet C)
    (b : ∀ᵐ x ∂μ,x∈A → degree (μ.restrict B) W x=μ.real B) (c : ∀ᵐ x ∂μ,x∈A → degree (μ.restrict C) W x=0) :
    rectangleValue μ W A B 1 ∧ rectangleValue μ W A C 0 := by
  refine ⟨(saturated_rectangle μ wm wb am bm).2 (rectangle_bill_constant μ wm wb am b),
    (saturated_rectangle μ wm wb am cm).1 ?_⟩
  simpa only [mul_zero] using rectangle_bill_constant μ wm wb am c

theorem atom_last_colour (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (binary : W=ᵐ[μ.prod μ] supportKernel W) (A B₀ B₁ C₀ C₁ : Set X)
    (am : MeasurableSet A) (bm : MeasurableSet B₀) (bn : MeasurableSet B₁) (cm : MeasurableSet C₀) (cn : MeasurableSet C₁)
    (bd : Disjoint B₀ B₁) (cd : Disjoint C₀ C₁) {a : ℝ} (pos : 0<a) (asize : μ.real A=2*a)
    (b0 : μ.real B₀=a) (b1 : μ.real B₁=a) (c0 : μ.real C₀=a) (c1 : μ.real C₁=a)
    (rows : ∀ᵐ x ∂μ,x∈A → degree (μ.restrict (B₀∪B₁)) W x=a ∧ degree (μ.restrict (C₀∪C₁)) W x=a)
    (cols : ∀ᵐ x ∂μ,x∈B₀ → degree (μ.restrict A) W x=a)
    (east : rectangleValue μ W B₀ C₁ 1) (west : rectangleValue μ W B₁ C₀ 1) :
    ∃ P Q : Set X,MeasurableSet P ∧ MeasurableSet Q ∧ Disjoint P Q ∧ P∪Q=A ∧ μ.real P=a ∧ μ.real Q=a ∧
      (rectangleValue μ W P B₀ 1 ∧ rectangleValue μ W P B₁ 0) ∧ (rectangleValue μ W P C₀ 1 ∧ rectangleValue μ W P C₁ 0) ∧
      (rectangleValue μ W Q B₁ 1 ∧ rectangleValue μ W Q B₀ 0) ∧ (rectangleValue μ W Q C₁ 1 ∧ rectangleValue μ W Q C₀ 0) := by
  let P:=A∩{x | 0<degree (μ.restrict B₀) W x}
  let Q:=A \ P
  have pm : MeasurableSet P:=am.inter (measurableSet_lt measurable_const (measurable_degree _ wm))
  have qm : MeasurableSet Q:=am.diff pm
  have ds : Disjoint P Q:=disjoint_left.mpr fun _ l r=>r.2 l
  have all : P∪Q=A:=by ext x;change (_ ∧ _) ∨ (_ ∧ ¬(_ ∧ _)) ↔ _;tauto
  have which:=atom_row_choice μ wm wb triangle binary A B₀ B₁ C₀ C₁ bm bn cm cn bd cd pos rows east west
  have plus:=which.mono fun x r=>(show x∈P → _ from fun hx=>(r hx.1).1 hx.2)
  have minus:=which.mono fun x r=>(show x∈Q → _ from fun hx=>(r hx.1).2 (fun p=>hx.2 ⟨hx.1,p⟩))
  have pb:=two_row_rectangles μ wm wb pm bm bn (plus.mono fun _ r h=>(r h).1.trans b0.symm) (plus.mono fun _ r h=>(r h).2.1)
  have pc:=two_row_rectangles μ wm wb pm cm cn (plus.mono fun _ r h=>(r h).2.2.1.trans c0.symm) (plus.mono fun _ r h=>(r h).2.2.2)
  have qb:=two_row_rectangles μ wm wb qm bn bm (minus.mono fun _ r h=>(r h).2.1.trans b1.symm) (minus.mono fun _ r h=>(r h).1)
  have qc:=two_row_rectangles μ wm wb qm cn cm (minus.mono fun _ r h=>(r h).2.2.2.trans c1.symm) (minus.mono fun _ r h=>(r h).2.2.1)
  have value:=rectangle_bill_constant μ wm wb bm cols
  rw [rectangle_reverse μ sy A B₀,←all,rectangle_union_left μ wm wb ds qm,rectangle_bill_from_value μ wm wb pm bm pb.1,
    rectangle_bill_from_value μ wm wb qm bm qb.2,mul_one,mul_zero,mul_zero,add_zero,b0] at value
  have mp:=mul_right_cancel₀ pos.ne' value
  have mq:=measureReal_union (μ:=μ) ds qm
  rw [all,asize,mp] at mq
  exact ⟨P,Q,pm,qm,ds,all,mp,by linarith only [mq],pb,pc,qb,qc⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.two_row_rectangles
#print axioms SparseHalfSuite.Graphon.atom_last_colour
