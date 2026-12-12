import Rigidity_KernelAttainment
import Rigidity_KernelCutContinuity

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Upper semicontinuity of the independence ratio for aligned cut convergence.
An ultralimit of square restrictions kills every positive superlevel of the limit
kernel, by Markov's inequality and the rectangle estimate. -/
theorem alpha_cut_upper (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (K : ℕ → X × X → ℝ)
    (mk : ∀ n,Measurable (K n)) {δ z : ℕ → ℝ} {a : ℝ} (dz : Tendsto δ atTop (𝓝 0))
    (cut : ∀ n,rectBound μ (fun p => W p-K n p) (δ n))
    (near : Tendsto z atTop (𝓝 a)) (lower : ∀ n,z n≤kernelAlpha μ (K n)) :
    a≤kernelAlpha μ W := by
  classical
  choose D good mass using fun n => independence_attained μ (mk n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν,le,one,two⟩ := restriction_square_limit μ (fun n => (D n).val) U
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (le univ) (measure_lt_top μ univ)⟩
  let box n := (D n).val ×ˢ (D n).val
  let m n := (μ.prod μ).restrict (box n)
  have total : a ≤ ν.real univ := by
    apply le_of_tendsto_of_tendsto (near.mono_left (Ultrafilter.of_le atTop)) (one univ MeasurableSet.univ)
    exact Eventually.of_forall fun n => by simpa [measureReal_restrict_apply_univ,mass] using lower n
  have energy (n) : (∫ p,W p ∂(m n)) ≤ δ n := by
    have zero : ∀ᵐ p ∂(m n), K n p=0 := by
      apply (ae_restrict_iff' ((D n).property.prod (D n).property)).2
      exact (good n).2.mono fun _ h hbox => h hbox.1 hbox.2
    have eq : (∫ p,W p-K n p ∂(m n)) = ∫ p,W p ∂(m n) :=
      integral_congr_ae (zero.mono fun p h => by simp [h])
    exact eq ▸ (le_abs_self _).trans (cut n _ _ (D n).property (D n).property)
  have super (t : ℝ) (pos : 0<t) : ∀ᵐ p ∂(ν.prod ν), W p<t := by
    let S := {p | t ≤ W p}
    have ms : MeasurableSet S := measurableSet_le measurable_const hm
    have bound : t*(ν.prod ν).real S ≤ 0 := by
      apply le_of_tendsto_of_tendsto ((two S ms).const_mul t) (dz.mono_left (Ultrafilter.of_le atTop))
      apply Eventually.of_forall
      intro n
      exact (mul_meas_ge_le_integral_of_nonneg (μ := m n) (Eventually.of_forall fun p => (hw p).1)
        (bounded_integrable (m n) hm hw) t).trans (energy n)
    have null := (measureReal_eq_zero_iff (measure_ne_top (ν.prod ν) S)).mp
      (le_antisymm (nonpos_of_mul_nonpos_right bound pos) measureReal_nonneg)
    simpa only [ae_iff,not_lt] using null
  have zero : ∀ᵐ p ∂(ν.prod ν), W p=0 := by
    have small := ae_all_iff.2 (fun n : ℕ => super (1/((n:ℝ)+1)) (by positivity))
    filter_upwards [small] with p hp
    apply le_antisymm _ (hw p).1
    exact le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => (hp n).le)
  obtain ⟨B,ac,large⟩ := null_support μ le
  have vanish : ∀ᵐ p ∂((μ.restrict B.val).prod (μ.restrict B.val)), W p=0 := (ac.prod ac).ae_le zero
  rw [Measure.prod_restrict,ae_restrict_iff' (B.property.prod B.property)] at vanish
  exact total.trans (large.trans (independent_le_alpha μ ⟨B.property,vanish.mono fun _ h h₁ h₂ => h ⟨h₁,h₂⟩⟩))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.alpha_cut_upper

