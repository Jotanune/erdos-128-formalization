import Rigidity_ThirdCarrier
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- The same free ultrafilter can be used for every member of a finite cover.
Testing the limit against arbitrary measurable sets retains their multiplicity. -/
theorem saturated_independent_limit (μ : Measure X) [IsProbabilityMeasure μ] {W : X×X→ℝ}
    (wm : Measurable W) (wb : ∀ p,W p∈Icc 0 1) (K : ℕ→X×X→ℝ) (D : ℕ→Set X)
    (stable : ∀ n,stableSet μ (K n) (D n)) (δ : ℕ→ℝ) (dz : Tendsto δ atTop (𝓝 0))
    (near : ∀ n,rectBound μ (fun p=>W p-K n p) (δ n))
    (totals : Tendsto (fun n=>μ.real (D n)) atTop (𝓝 (kernelAlpha μ W)))
    (U : Ultrafilter ℕ) (free : (U : Filter ℕ)≤atTop) :
    ∃ B : MeasSet X, stableSet μ W B.val ∧ μ.real B.val=kernelAlpha μ W ∧
        ∀ S,MeasurableSet S → Tendsto (fun n=>(μ.restrict (D n)).real S) U (𝓝 ((μ.restrict B.val).real S)) := by
  obtain ⟨ν,dom,one,two⟩ := restriction_square_limit μ D U
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (dom univ) (measure_lt_top μ univ)⟩
  have large : kernelAlpha μ W=ν.real univ := tendsto_nhds_unique (totals.mono_left free)
    (by simpa only [measureReal_restrict_apply_univ] using one univ MeasurableSet.univ)
  let m n := (μ.prod μ).restrict (D n ×ˢ D n)
  have cost n : (∫ p,W p ∂(m n))≤δ n := by
    have vanish : ∀ᵐ p ∂(m n),K n p=0 := by
      apply (ae_restrict_iff' ((stable n).1.prod (stable n).1)).2
      exact (stable n).2.mono fun _ h hbox=>h hbox.1 hbox.2
    have eq : (∫ p,W p-K n p ∂(m n))=∫ p,W p ∂(m n) := integral_congr_ae (vanish.mono fun p h=>by simp [h])
    exact eq ▸ (le_abs_self _).trans (near n _ _ (stable n).1 (stable n).1)
  have super (t : ℝ) (tp : 0<t) : ∀ᵐ p ∂(ν.prod ν),W p<t := by
    let S := {p | t≤W p}
    have ms : MeasurableSet S := measurableSet_le measurable_const wm
    have bd : t*(ν.prod ν).real S≤0 := by
      apply le_of_tendsto_of_tendsto ((two S ms).const_mul t) (dz.mono_left free)
      exact Eventually.of_forall fun n=>(mul_meas_ge_le_integral_of_nonneg (μ:=m n)
        (Eventually.of_forall fun p=>(wb p).1) (bounded_integrable (m n) wm wb) t).trans (cost n)
    have null := (measureReal_eq_zero_iff (measure_ne_top (ν.prod ν) S)).mp
      (le_antisymm (nonpos_of_mul_nonpos_right bd tp) measureReal_nonneg)
    simpa only [ae_iff,not_lt] using null
  have zero : ∀ᵐ p ∂(ν.prod ν),W p=0 := by
    filter_upwards [ae_all_iff.2 (fun n : ℕ=>super (1/((n:ℝ)+1)) (by positivity))] with p hp
    exact (le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n=>(hp n).le)).antisymm (wb p).1
  obtain ⟨B,hB,size,eq⟩ := saturated_carrier μ dom zero large.le
  exact ⟨B,hB,size,eq ▸ one⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_independent_limit
