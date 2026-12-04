import Rigidity_AtomAnchor
open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem complete_rectangle_row_product (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0)
    (binary : W=ᵐ[μ.prod μ] supportKernel W) {S T : Set X} (sm : MeasurableSet S) (tm : MeasurableSet T)
    (complete : rectangleValue μ W S T 1) :
    ∀ᵐ x ∂μ,degree (μ.restrict S) W x*degree (μ.restrict T) W x=0 := by
  filter_upwards [neighbours_stable μ wm wb triangle,Measure.ae_ae_of_ae_prod binary] with x nx bx
  let N:=neighbours W x
  have nm : MeasurableSet N:=nx.1
  have on : rectangleValue μ W (S∩N) (T∩N) 1:=complete.mono fun _ v s t=>v s.1 t.1
  have off : rectangleValue μ W (S∩N) (T∩N) 0:=nx.2.mono fun _ v s t=>v s.2 t.2
  have lo:=rectangle_bill_from_value μ wm wb (sm.inter nm) (tm.inter nm) on
  have hi:=rectangle_bill_from_value μ wm wb (sm.inter nm) (tm.inter nm) off
  rw [mul_one] at lo
  rw [mul_zero,mul_zero] at hi
  rw [←binary_neighbour_mass μ wm x S bx,←binary_neighbour_mass μ wm x T bx]
  exact lo.symm.trans hi

theorem atom_row_choice (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ} (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1)
    (triangle : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (binary : W=ᵐ[μ.prod μ] supportKernel W)
    (A B₀ B₁ C₀ C₁ : Set X) (bm : MeasurableSet B₀) (bn : MeasurableSet B₁) (cm : MeasurableSet C₀) (cn : MeasurableSet C₁)
    (bd : Disjoint B₀ B₁) (cd : Disjoint C₀ C₁) {a : ℝ} (pos : 0<a)
    (rows : ∀ᵐ x ∂μ,x∈A → degree (μ.restrict (B₀∪B₁)) W x=a ∧ degree (μ.restrict (C₀∪C₁)) W x=a)
    (east : rectangleValue μ W B₀ C₁ 1) (west : rectangleValue μ W B₁ C₀ 1) :
    let d (S : Set X):=degree (μ.restrict S) W
    ∀ᵐ x ∂μ,x∈A → (0<d B₀ x → d B₀ x=a ∧ d B₁ x=0 ∧ d C₀ x=a ∧ d C₁ x=0) ∧
                   (¬0<d B₀ x → d B₀ x=0 ∧ d B₁ x=a ∧ d C₀ x=0 ∧ d C₁ x=a) := by
  intro d
  filter_upwards [rows,complete_rectangle_row_product μ wm wb triangle binary bm cn east,
    complete_rectangle_row_product μ wm wb triangle binary bn cm west] with x row e w
  intro hx
  obtain ⟨b,c⟩:=row hx
  rw [degree_union μ wm wb bd bn] at b
  rw [degree_union μ wm wb cd cn] at c
  change d B₀ x+d B₁ x=a at b
  change d C₀ x+d C₁ x=a at c
  change d B₀ x*d C₁ x=0 at e
  change d B₁ x*d C₀ x=0 at w
  constructor
  · intro yes
    have q:=(mul_eq_zero.mp e).resolve_left yes.ne'
    have r : d C₀ x=a:=by linarith only [c,q]
    have s:=(mul_eq_zero.mp w).resolve_right (r.trans_ne pos.ne')
    exact ⟨by linarith only [b,s],s,r,q⟩
  · intro no
    have z := le_antisymm (not_lt.mp no) (degree_range (μ.restrict B₀) wm wb x).1
    have r : d B₁ x=a:=by linarith only [b,z]
    have s:=(mul_eq_zero.mp w).resolve_left (r.trans_ne pos.ne')
    exact ⟨z,r,s,by linarith only [c,s]⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.complete_rectangle_row_product
#print axioms SparseHalfSuite.Graphon.atom_row_choice
