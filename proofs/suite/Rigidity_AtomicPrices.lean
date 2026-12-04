import Rigidity_KernelQuantile
import Rigidity_Scalar

open MeasureTheory Set Filter
namespace SparseHalfSuite.Pairs
noncomputable section
variable {J : Type}

def priceLaw (u v : J → ℝ) : Measure ℝ :=
  Measure.sum (fun i => ENNReal.ofReal (u i) • Measure.dirac (v i))
def pricePart (u v : J → ℝ) (S : Set ℝ) : J → ℝ := (v ⁻¹' S).indicator u

theorem law_on_set (u v : J → ℝ) (non : ∀ i, 0 ≤ u i) (su : Summable u)
    {S : Set ℝ} (hs : MeasurableSet S) :
    priceLaw u v S = ENNReal.ofReal (∑' i, pricePart u v S i) := by
  classical
  have pos i : 0 ≤ pricePart u v S i := indicator_nonneg (fun i _ => non i) _
  have small i : pricePart u v S i ≤ u i := by
    by_cases h : v i ∈ S <;> simp [pricePart,Set.indicator,h,non i]
  rw [priceLaw,Measure.sum_apply _ hs,ENNReal.ofReal_tsum_of_nonneg pos (Summable.of_nonneg_of_le pos small su)]
  apply tsum_congr
  intro i
  by_cases h : v i ∈ S <;> simp [Measure.smul_apply,Measure.dirac_apply' _ hs,Set.indicator,pricePart,h]

theorem finite_prices (u v : J → ℝ) (non : ∀ i, 0 ≤ u i) (su : Summable u) :
    IsFiniteMeasure (priceLaw u v) :=
  ⟨by rw [law_on_set u v non su MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem real_price_part (u v : J → ℝ) (non : ∀ i, 0 ≤ u i) (su : Summable u)
    {S : Set ℝ} (hs : MeasurableSet S) : (priceLaw u v).real S = ∑' i, pricePart u v S i := by
  rw [measureReal_def,law_on_set u v non su hs,ENNReal.toReal_ofReal]
  exact tsum_nonneg fun i => indicator_nonneg (fun i _ => non i) _

theorem countable_threshold (u v : J → ℝ) (un : ∀ i, 0 ≤ u i) (su : Summable u)
    {m b : ℝ} (p0 : ∀ i, 0 < v i) (pb : ∀ i, v i ≤ b) (positive : 0 < m)
    (room : m ≤ ∑' i,u i) :
    ∃ t, 0 < t ∧ t ≤ b ∧ (∑' i,pricePart u v (Iio t) i) ≤ m ∧ m ≤ ∑' i,pricePart u v (Iic t) i := by
  classical
  letI := finite_prices u v un su
  have zero : (priceLaw u v).real (Iic 0) = 0 := by
    rw [real_price_part u v un su measurableSet_Iic]
    simp [pricePart,Set.indicator,not_le.mpr (p0 _)]
  have full : m ≤ (priceLaw u v).real (Iic b) := by
    rw [real_price_part u v un su measurableSet_Iic]
    simpa [pricePart,Set.indicator,pb] using room
  obtain ⟨t,ht,tc,below,upto⟩ := Graphon.purchase_quantile (priceLaw u v) zero positive full
  rw [real_price_part u v un su measurableSet_Iio] at below
  rw [real_price_part u v un su measurableSet_Iic] at upto
  exact ⟨t,ht,tc,below,upto⟩

end
end SparseHalfSuite.Pairs
#print axioms SparseHalfSuite.Pairs.law_on_set
#print axioms SparseHalfSuite.Pairs.finite_prices
#print axioms SparseHalfSuite.Pairs.real_price_part
#print axioms SparseHalfSuite.Pairs.countable_threshold

