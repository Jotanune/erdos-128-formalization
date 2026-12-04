import Rigidity_KernelTwinMass
import Rigidity_RowInterfaces

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem finite_twin_model (μ : Measure X) [IsProbabilityMeasure μ] [IsSeparable μ]
    {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p,W p∈Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) {c D : ℝ} (c0 : 0<c) (cD : c<D) (D1 : D<1/2)
    (reg : (∫ x,(degree μ W x-D)^2 ∂μ)=0)
    (cod : (∫ p,codegreeError μ W c D p ∂(μ.prod μ))=0)
    (tri : (∫ p,triangleTerm W p ∂((μ.prod μ).prod μ))=0) :
    let r := sectionTrace μ (measurable_edges hm)
    let P := positiveRows μ r
    let m := (D^2-c*(1-D))/(D-c)
    P.Finite ∧ 0<m ∧ ∃ (idx : X→P) (B : P→P→ℝ),
      (∀ i,MeasurableSet (block idx i)) ∧ (∀ i,μ.real (block idx i)=m) ∧
      (∀ᵐ x ∂μ,(idx x).val=r x) ∧ (∀ i j,B i j=0 ∨ B i j=1) ∧
      ∀ᵐ p ∂(μ.prod μ),W p=B (idx p.1) (idx p.2) := by
  classical
  let r := sectionTrace μ (measurable_edges hm)
  let P := positiveRows μ r
  let m := (D^2-c*(1-D))/(D-c)
  obtain ⟨degs,pairs⟩ := defects_vanish μ hm hw c0 cD D1 reg cod tri
  have law := common_atom_mass μ hm hw sy c0 cD degs pairs
  have pos := (finite_row_law μ r (measurable_fibre _ _ ) law).1
  obtain ⟨idx,fin,meas,mass,ag⟩ := realize_row_partition μ r (measurable_fibre _ _) law
  haveI : Countable P := fin.countable.to_subtype
  let g (i : P) := i.val.out.val.indicator (fun _=>(1:ℝ))
  have mg (i : P) : Measurable (g i) := measurable_const.indicator i.val.out.property
  have bin (i : P) (x : X) : g i x=0 ∨ g i x=1 := by by_cases h : x∈i.val.out.val <;> simp [g,h]
  have binary := Measure.ae_ae_of_ae_prod (pairs.mono fun p h =>
    show W p=0 ∨ W p=1 from h.elim (fun v=>Or.inl v.1) (fun v=>Or.inr v.1))
  have rows : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,W (x,y)=g (idx x) y := by
    filter_upwards [ag,binary] with x a bits
    have e : Quotient.mk (traceRel μ) (⟨edgeRow W x,measurable_prodMk_left (measurable_edges hm)⟩ : MeasSet X) =
        Quotient.mk _ (idx x).val.out := a.symm.trans (Quotient.out_eq _).symm
    have sets : edgeRow W x =ᵐ[μ] (idx x).val.out.val := Quotient.exact e
    filter_upwards [sets,bits] with y eq bit
    have iffxy : 0<W (x,y) ↔ y∈(idx x).val.out.val := Iff.of_eq eq
    rcases bit with h|h
    · have off : y∉(idx x).val.out.val := fun hit=>by have := iffxy.mpr hit;linarith
      simp [g,h,off]
    · have on : y∈(idx x).val.out.val := iffxy.mp (by linarith)
      simp [g,h,on]
  have live i : 0<μ (block idx i) := by
    apply pos_iff_ne_zero.mpr;intro zero
    have z := (measureReal_eq_zero_iff (measure_ne_top μ (block idx i))).mpr zero
    exact (ne_of_gt pos) ((mass i).symm.trans z)
  obtain ⟨B,hB,realize⟩ := constant_interfaces μ hm sy idx meas live g mg bin rows
  exact ⟨fin,pos,idx,B,meas,mass,ag,hB,realize⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_twin_model
