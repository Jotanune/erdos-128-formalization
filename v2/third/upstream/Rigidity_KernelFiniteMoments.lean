import Rigidity_KernelDefects
import Rigidity_Quotient

open MeasureTheory Set Filter R3Spectral
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X I : Type} [MeasurableSpace X] [Fintype I]

theorem finite_label_integral (μ : Measure X) [IsFiniteMeasure μ] (idx : X→I)
    (mc : ∀ i, MeasurableSet (block idx i)) (f : I→ℝ) :
    (∫ x, f (idx x) ∂μ)=∑ i,f i*partMass μ idx i := by
  simpa [occupation,partMass] using block_integral μ idx mc (integrable_const (μ:=μ) (1:ℝ)) f

theorem finite_model_moments (μ : Measure X) [IsFiniteMeasure μ] (idx : X→I)
    (mc : ∀ i, MeasurableSet (block idx i)) {W : X×X→ℝ} (B : M I)
    (model : ∀ᵐ p ∂(μ.prod μ), W p=B (idx p.1) (idx p.2)) :
    (∀ᵐ x ∂μ, degree μ W x=row B (partMass μ idx) (idx x)) ∧
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, commonDegree μ W (x,y)=Twins.codeg B (partMass μ idx) (idx x) (idx y) := by
  have ae := Measure.ae_ae_of_ae_prod model
  constructor
  · filter_upwards [ae] with x hx
    exact (integral_congr_ae hx).trans (finite_label_integral μ idx mc (B (idx x)))
  · filter_upwards [ae] with x hx
    filter_upwards [ae] with y hy
    have e : (fun z=>W (x,z)*W (y,z)) =ᵐ[μ] fun z=>B (idx x) (idx z)*B (idx y) (idx z) :=
      (hx.and hy).mono fun _ ⟨l,r⟩=>congrArg₂ (·*·) l r
    rw [commonDegree,integral_congr_ae e,finite_label_integral μ idx mc (fun i=>B (idx x) i*B (idx y) i)]
    unfold Twins.codeg;apply Finset.sum_congr rfl;intro i _;ring

omit [Fintype I] in theorem all_positive_labels (μ : Measure X) (idx : X→I) (pos : ∀ i,0<μ (block idx i))
    {P : I→Prop} (good : ∀ᵐ x ∂μ,P (idx x)) : ∀ i,P i := by
  intro i
  by_contra ng
  have skip : ∀ᵐ x ∂μ,x∉block idx i := good.mono fun _ hx mem=>ng (mem ▸ hx)
  exact (ne_of_gt (pos i)) (by simpa [ae_iff] using skip)

omit [Fintype I] in theorem all_positive_pairs (μ : Measure X) (idx : X→I) (pos : ∀ i,0<μ (block idx i))
    {P : I→I→Prop} (good : ∀ᵐ x ∂μ,∀ᵐ y ∂μ,P (idx x) (idx y)) : ∀ i j,P i j :=
  all_positive_labels μ idx pos (good.mono fun _ h=>all_positive_labels μ idx pos h)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.finite_label_integral
#print axioms SparseHalfSuite.Graphon.finite_model_moments
#print axioms SparseHalfSuite.Graphon.all_positive_labels
#print axioms SparseHalfSuite.Graphon.all_positive_pairs
