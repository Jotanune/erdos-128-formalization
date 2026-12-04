import Rigidity_ThirdRelabel
import Rigidity_KernelDefectLimits
open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

theorem third_variance_cap {U : ℝ×ℝ→ℝ} (hu : AdmissibleKernel U) {e : ℝ}
    (floor : ∀ᵐ x ∂levelMeasure,1/3-e≤degree levelMeasure U x)
    (alpha : kernelAlpha levelMeasure U≤1/3+e) : degreeVariance U (1/3)≤e^2 := by
  let d := degree levelMeasure U
  have int : Integrable (fun x=>(d x-1/3)^2) levelMeasure := by
    refine bounded_integrable _ (((measurable_degree _ hu.meas).sub measurable_const).pow_const 2) (b:=1) ?_
    intro x;have ran : d x∈Icc 0 1 := by simpa [d] using degree_range levelMeasure hu.meas hu.range x
    exact ⟨sq_nonneg _,by nlinarith only [ran.1,ran.2,mul_nonneg ran.1 (sub_nonneg.mpr ran.2)]⟩
  have bound : ∀ᵐ x ∂levelMeasure,(d x-1/3)^2≤e^2 := by
    filter_upwards [floor,degree_below_independence levelMeasure hu.meas hu.range hu.triangle] with x l h
    change 1/3-e≤d x at l
    change d x≤_ at h
    nlinarith only [mul_nonneg (show 0≤e+(d x-1/3) by linarith) (show 0≤e-(d x-1/3) by linarith)]
  simpa [degreeVariance,d] using integral_mono_ae int (integrable_const (e^2)) bound

theorem third_regular_limit (U : ℕ→ℝ×ℝ→ℝ) (hu : ∀ n,AdmissibleKernel (U n))
    {W : ℝ×ℝ→ℝ} (hw : AdmissibleKernel W) (e : ℕ→ℝ) (lim : Tendsto e atTop (𝓝 0))
    (floor : ∀ n,∀ᵐ x ∂levelMeasure,1/3-e n≤degree levelMeasure (U n) x)
    (alpha : ∀ n,kernelAlpha levelMeasure (U n)≤1/3+e n)
    (stars : ∀ k,Tendsto (fun n=>starDensity levelMeasure (U n) k) atTop (𝓝 (starDensity levelMeasure W k))) :
    ∀ᵐ x ∂levelMeasure,degree levelMeasure W x=1/3 := by
  have conv : Tendsto (fun n=>degreeVariance (U n) (1/3)) atTop (𝓝 (degreeVariance W (1/3))) := by
    simp only [degreeVariance,degree_defect_stars levelMeasure hw.meas hw.range,
      fun n=>degree_defect_stars levelMeasure (hu n).meas (hu n).range]
    exact ((stars 2).sub ((stars 1).const_mul (2*(1/3)))).add_const ((1/3)^2)
  have zero := le_of_tendsto_of_tendsto' conv (lim.pow 2) (fun n=>third_variance_cap (hu n) (floor n) (alpha n))
  have vanish : degreeVariance W (1/3)=0 := le_antisymm (by simpa using zero) (integral_nonneg (fun _=>sq_nonneg _))
  have int : Integrable (fun x=>(degree levelMeasure W x-1/3)^2) levelMeasure := by
    refine bounded_integrable _ (((measurable_degree _ hw.meas).sub measurable_const).pow_const 2) (b:=1) ?_
    intro x;have ran : degree levelMeasure W x∈Icc 0 1 := by simpa using degree_range levelMeasure hw.meas hw.range x
    exact ⟨sq_nonneg _,by nlinarith only [ran.1,ran.2,mul_nonneg ran.1 (sub_nonneg.mpr ran.2)]⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) int).mp vanish] with x hx
  change (degree levelMeasure W x-1/3)^2=0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.third_variance_cap
#print axioms SparseHalfSuite.Graphon.third_regular_limit
