import Rigidity_ThirdRegular
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

/-- Failure of a uniform window produces an exactly regular limit with the same independence number.
No classification of the resulting limit is assumed here. -/
theorem third_limit_witness (compactness : KernelCutCompactness) (counting : StarBookCounting)
    {b : ℝ} (sequence : ∀ η : ℝ,0<η → ∃ U : ℝ×ℝ→ℝ, AdmissibleKernel U ∧
        (∀ᵐ x ∂levelMeasure,1/3-η≤degree levelMeasure U x) ∧
        kernelAlpha levelMeasure U≤1/3+η ∧ b<kernelBeta levelMeasure U) :
    ∃ W : ℝ×ℝ→ℝ,AdmissibleKernel W ∧ (∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3) ∧
      kernelAlpha levelMeasure W=1/3 ∧ b≤kernelBeta levelMeasure W := by
  let η (n : ℕ) := 1/((n:ℝ)+1)
  have ep n : 0<η n := by dsimp [η];positivity
  choose U hu low high bad using fun n=>sequence (η n) (ep n)
  obtain ⟨φ,increase,W,hw,e,δ,dist,near⟩ := compactness U hu
  let V n := relabelKernel (e n) (U (φ n))
  have hv n : AdmissibleKernel (V n) := relabel_admissible (e n) (near n).1 (hu (φ n))
  have transformed n (x : ℝ) : degree levelMeasure (V n) x=degree levelMeasure (U (φ n)) (e n x) :=
    (near n).1.integral_comp' (fun y=>U (φ n) (e n x,y))
  have floors n : ∀ᵐ x ∂levelMeasure,1/3-η (φ n)≤degree levelMeasure (V n) x := by
    filter_upwards [(near n).1.quasiMeasurePreserving.ae (low (φ n))] with x hx
    rw [transformed];exact hx
  have alphas n : kernelAlpha levelMeasure (V n)≤1/3+η (φ n) :=
    (relabel_alpha levelMeasure (e n) (near n).1 (hu (φ n)).meas).trans_le (high (φ n))
  have reverse n : rectBound levelMeasure (fun p=>V n p-W p) (δ n) := by
    intro S T hs ht
    have old := (near n).2 S T hs ht
    have neg : (fun p=>V n p-W p)=(fun p=>-(W p-V n p)) := by funext p;ring
    change |∫ p in S ×ˢ T,(fun p=>V n p-W p) p ∂(levelMeasure.prod levelMeasure)|≤_
    rw [neg];simpa only [integral_neg,abs_neg] using old
  have limit : Tendsto (fun n=>η (φ n)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp increase.tendsto_atTop
  have cap := third_alpha_limit levelMeasure (fun n=>(hv n).meas) (fun n=>(hv n).range) hw.meas hw.range
    (fun n=>(hv n).triangle) (fun n=>η (φ n)) δ (fun n=>(ep _).le) limit dist floors alphas reverse
  obtain ⟨cost,stars,_⟩ := cut_moment_limits counting (fun n=>U (φ n)) (fun n=>hu (φ n)) hw e dist near
  have regular := third_regular_limit (fun n=>U (φ n)) (fun n=>hu (φ n)) hw _ limit (fun n=>low (φ n)) (fun n=>high (φ n)) stars
  have witness := (regular.and (degree_below_independence levelMeasure hw.meas hw.range hw.triangle)).exists
  obtain ⟨x,hx,ax⟩ := witness
  exact ⟨W,hw,regular,cap.antisymm (hx ▸ ax),le_of_tendsto_of_tendsto' tendsto_const_nhds cost (fun n=>(bad (φ n)).le)⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.third_limit_witness
