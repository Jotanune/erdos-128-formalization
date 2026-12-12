import Rigidity_KernelFiniteMoments
open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

theorem finite_pair_laws (μ : Measure X) [IsProbabilityMeasure μ] (idx : X→I)
    (mc : ∀ i, MeasurableSet (block idx i)) (pos : ∀ i,0<μ (block idx i)) {W : X×X→ℝ}
    (B : M I) (model : ∀ᵐ p ∂(μ.prod μ), W p=B (idx p.1) (idx p.2))
    (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap) {c D : ℝ} (reg : ∀ᵐ x ∂μ,degree μ W x=D)
    (pairs : ∀ᵐ p ∂(μ.prod μ), (W p=0 ∧ (commonDegree μ W p=c ∨ commonDegree μ W p=D)) ∨
      (W p=1 ∧ commonDegree μ W p=0))
    (twins : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,idx x=idx y ↔ commonDegree μ W (x,y)=D) :
    let w := partMass μ idx
    symm B ∧ capacities w ∧ (∀ i,0<w i) ∧ (∀ i,row B w i=D) ∧
    (∀ i j,i=j ↔ Twins.codeg B w i j=D) ∧
    ∀ i j,(B i j=0 ∧ (Twins.codeg B w i j=c ∨ Twins.codeg B w i j=D)) ∨
      (B i j=1 ∧ Twins.codeg B w i j=0) := by
  let w := partMass μ idx
  obtain ⟨degs,codes⟩ := finite_model_moments μ idx mc B model
  have swap := (Measure.measurePreserving_swap (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae model
  have sym : ∀ᵐ p ∂(μ.prod μ), B (idx p.1) (idx p.2)=B (idx p.2) (idx p.1) :=
    (model.and (sy.and swap)).mono fun _ ⟨a,b,c⟩=>a.symm.trans (b.trans c)
  have summ := finite_label_integral μ idx mc (fun _=>(1:ℝ))
  have cap : capacities w := ⟨fun i=>measureReal_nonneg,by simpa [w] using summ.symm⟩
  refine ⟨all_positive_pairs μ idx pos (Measure.ae_ae_of_ae_prod sym),cap,
    fun i=>ENNReal.toReal_pos (ne_of_gt (pos i)) (measure_ne_top μ _),
    all_positive_labels μ idx pos ((degs.and reg).mono fun _ ⟨a,b⟩=>a.symm.trans b),
    all_positive_pairs μ idx pos ?_,all_positive_pairs μ idx pos ?_⟩
  · filter_upwards [codes,twins] with x cx tx
    filter_upwards [cx,tx] with y pair eq
    simpa only [← pair] using eq
  · filter_upwards [codes,Measure.ae_ae_of_ae_prod pairs,Measure.ae_ae_of_ae_prod model] with x cx px mx
    filter_upwards [cx,px,mx] with y code cases edge
    simpa only [← code,← edge] using cases
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_pair_laws
