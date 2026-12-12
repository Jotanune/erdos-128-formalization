import Rigidity_KernelMonotone
import Rigidity_KernelDecomposition

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def supportKernel (W : X × X → ℝ) := (edges W).indicator (fun _ => (1 : ℝ))
def stableSet (μ : Measure X) (W : X × X → ℝ) (A : Set X) :=
  MeasurableSet A ∧ ∀ᵐ p ∂(μ.prod μ), p.1 ∈ A → p.2 ∈ A → W p = 0

theorem support_data {W : X × X → ℝ} (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) :
    Measurable (supportKernel W) ∧ (∀ p, supportKernel W p ∈ Icc 0 1) ∧
    (∀ p, W p ≤ supportKernel W p) ∧ (∀ p, supportKernel W p = 0 ↔ W p = 0) := by
  classical
  have pos (p) (h : 0 < W p) : supportKernel W p = 1 :=
    indicator_of_mem (show p ∈ edges W from h) _
  have off (p) (h : ¬ 0 < W p) : supportKernel W p = 0 :=
    indicator_of_notMem (show p ∉ edges W from h) _
  refine ⟨measurable_const.indicator (measurable_edges hm), ?_, ?_, ?_⟩
  · intro p; by_cases h : 0 < W p
    · rw [pos p h]; exact ⟨zero_le_one,le_rfl⟩
    · rw [off p h]; exact ⟨le_rfl,zero_le_one⟩
  · intro p; by_cases h : 0 < W p
    · rw [pos p h]; exact (hw p).2
    · rw [off p h]; exact le_of_not_gt h
  · intro p; by_cases h : 0 < W p
    · simp [pos p h,ne_of_gt h]
    · simp [off p h,le_antisymm (le_of_not_gt h) (hw p).1]

theorem support_independent (μ : Measure X) {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (A : Set X) :
    stableSet μ (supportKernel W) A ↔ stableSet μ W A := by
  simp only [stableSet,(support_data hm hw).2.2.2]

theorem support_triangle (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) :
    ∫ p, triangleTerm (supportKernel W) p ∂((μ.prod μ).prod μ) = 0 := by
  have nn (p : (X × X) × X) : 0 ≤ triangleTerm W p :=
    mul_nonneg (mul_nonneg (hw _).1 (hw _).1) (hw _).1
  have zero := (integral_eq_zero_iff_of_nonneg nn (triangle_integrable μ hm hw)).mp ht
  have eq : triangleTerm (supportKernel W) =ᵐ[(μ.prod μ).prod μ] 0 := by
    filter_upwards [zero] with p hp
    change triangleTerm W p = 0 at hp
    simpa only [triangleTerm,mul_eq_zero,(support_data hm hw).2.2.2,Pi.zero_apply] using hp
  rw [integral_congr_ae eq]
  exact integral_zero ..

theorem support_beta (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) :
    kernelBeta μ W ≤ kernelBeta μ (supportKernel W) := by
  obtain ⟨meas,bounds,order,_⟩ := support_data hm hw
  exact beta_order μ hm meas hw bounds (Eventually.of_forall order)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.support_data
#print axioms SparseHalfSuite.Graphon.support_independent
#print axioms SparseHalfSuite.Graphon.support_triangle
#print axioms SparseHalfSuite.Graphon.support_beta

