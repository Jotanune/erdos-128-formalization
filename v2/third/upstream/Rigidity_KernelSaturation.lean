import Rigidity_KernelMonotone

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X]

/-- At an optimum of the larger kernel, equality of both optimal values leaves no
loss on the part charged by the test. -/
theorem saturated_test (μ : Measure X) {U W : X × X → ℝ} (mu : Measurable U) (mw : Measurable W)
    (bu : ∀ p, U p ∈ Icc 0 1) (bw : ∀ p, W p ∈ Icc 0 1) (order : W ≤ᵐ[μ.prod μ] U)
    {f : X → ℝ} (hf : f ∈ physical μ) (pay : kernelEnergy μ U f ≤ kernelBeta μ W) :
    ∀ᵐ p ∂(μ.prod μ), 0 < f p.1 * f p.2 → W p = U p := by
  have lower := beta_le_test μ (fun p => (bw p).1) hf
  have cmp := energy_order μ mw mu bw bu order hf
  have cost : kernelEnergy μ W f = kernelEnergy μ U f := le_antisymm cmp (pay.trans lower)
  unfold kernelEnergy at cost
  let g (p : X × X) := f p.1 * f p.2
  have same : (∫ p, W p*g p ∂(μ.prod μ)) = ∫ p, U p*g p ∂(μ.prod μ) := by linarith
  have cmp' : (fun p => W p*g p) ≤ᵐ[μ.prod μ] fun p => U p*g p := by
    filter_upwards [order,product_nonnegative μ (hf.2.1.mono fun _ h => h.1)] with p ho hn
    exact mul_le_mul_of_nonneg_right ho hn
  have eq := (integral_eq_iff_of_ae_le (integrable_energy μ mw bw hf.1)
    (integrable_energy μ mu bu hf.1) cmp').mp same
  filter_upwards [eq] with p hp
  exact fun pos => mul_right_cancel₀ (ne_of_gt pos) hp

/-- Countably many optimal tests suffice to restore a binary support up to a null set. -/
theorem restore_blocks [Countable J] (μ : Measure X) {U W : X × X → ℝ}
    (mu : Measurable U) (mw : Measurable W) (bu : ∀ p, U p ∈ Icc 0 1) (bw : ∀ p, W p ∈ Icc 0 1)
    (order : W ≤ᵐ[μ.prod μ] U) (f : J → X → ℝ) (hf : ∀ j, f j ∈ physical μ)
    (pay : ∀ j, kernelEnergy μ U (f j) ≤ kernelBeta μ W)
    (cover : ∀ᵐ p ∂(μ.prod μ), 0 < U p → ∃ j, 0 < f j p.1 * f j p.2) : W =ᵐ[μ.prod μ] U := by
  have all := ae_all_iff.mpr (fun j => saturated_test μ mu mw bu bw order (hf j) (pay j))
  filter_upwards [order,cover,all] with p h le all
  by_cases pos : 0 < U p
  · obtain ⟨j,hj⟩ := le pos
    exact all j hj
  · exact h.antisymm ((not_lt.mp pos).trans (bw p).1)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_test
#print axioms SparseHalfSuite.Graphon.restore_blocks

