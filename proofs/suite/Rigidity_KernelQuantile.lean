import Rigidity_Fubini
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section

/-- Continuity of finite price mass as an upper threshold decreases. -/
theorem threshold_right (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) :
    Tendsto (fun r => ν.real (Iic r)) (𝓝[>] a) (𝓝 (ν.real (Iic a))) := by
  have eq : (⋂ r > a, Iic r) = Iic a := by
    ext x; simp only [mem_iInter,mem_Iic]
    constructor
    · intro h; by_contra! less
      obtain ⟨mid,l,r⟩ := exists_between less
      exact (not_le_of_gt r) (h mid l)
    · exact fun h _ bigger => h.trans bigger.le
  have limit := tendsto_measure_biInter_gt (μ := ν) (a := a) (s := fun r => Iic r)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hij => Iic_subset_Iic.mpr hij) ⟨a+1,by linarith,measure_ne_top _ _⟩
  rw [eq] at limit
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp limit

theorem threshold_left_tail (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ) :
    Tendsto (fun r => ν.real (Ioi (-r))) (𝓝[>] (-a)) (𝓝 (ν.real (Ici a))) := by
  have eq : (⋂ r > -a, Ioi (-r)) = Ici a := by
    ext x; simp only [mem_iInter,mem_Ioi,mem_Ici]
    constructor
    · intro h; by_contra! less
      obtain ⟨mid,l,r⟩ := exists_between less
      have hh := h (-mid) (by linarith)
      linarith
    · intro h r hr;linarith
  have limit := tendsto_measure_biInter_gt (μ := ν) (a := -a) (s := fun r : ℝ => Ioi (-r))
    (fun _ _ => measurableSet_Ioi.nullMeasurableSet)
    (fun _ _ _ hij => Ioi_subset_Ioi (neg_le_neg hij)) ⟨-a+1,by linarith,measure_ne_top _ _⟩
  rw [eq] at limit
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp limit

/-- The selected price is positive even for infinitely many positive prices accumulating at zero. -/
theorem purchase_quantile (ν : Measure ℝ) [IsFiniteMeasure ν] {m b : ℝ}
    (empty : ν.real (Iic 0) = 0) (pos : 0 < m) (full : m ≤ ν.real (Iic b)) :
    ∃ t, 0 < t ∧ t ≤ b ∧ ν.real (Iio t) ≤ m ∧ m ≤ ν.real (Iic t) := by
  let S := {r : ℝ | m ≤ ν.real (Iic r)}
  have low {r} (inS : r ∈ S) : 0 < r := by
    by_contra! non
    have le := measureReal_mono (μ := ν) (Iic_subset_Iic.mpr non)
    exact (not_lt_of_ge (show m ≤ ν.real (Iic r) from inS)) (lt_of_le_of_lt (le.trans_eq empty) pos)
  have bd : BddBelow S := ⟨0,fun _ h => (low h).le⟩
  let t := sInf S
  have some : S.Nonempty := ⟨b,full⟩
  have above : ∀ r > t, m ≤ ν.real (Iic r) := by
    intro r hr
    obtain ⟨k,hk,kr⟩ := exists_lt_of_csInf_lt some hr
    exact (show m ≤ ν.real (Iic k) from hk).trans (measureReal_mono (Iic_subset_Iic.mpr kr.le))
  have top : m ≤ ν.real (Iic t) := le_of_tendsto_of_tendsto tendsto_const_nhds (threshold_right ν t)
    (Filter.mem_of_superset self_mem_nhdsWithin fun r hr => above r hr)
  refine ⟨t,low top,csInf_le bd full,?_,top⟩
  have small {r} (hr : r < t) : ν.real (Iic r) < m := by
    by_contra! h
    exact (not_le_of_gt hr) (csInf_le bd (show r ∈ S from h))
  have tail : ν.real univ - m ≤ ν.real (Ici t) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (threshold_left_tail ν t)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have lt := small (show -r < t from by change -t < r at hr;linarith)
    have all := measureReal_add_measureReal_compl (μ := ν) (s := Iic (-r)) measurableSet_Iic
    rw [compl_Iic] at all
    linarith
  have all := measureReal_add_measureReal_compl (μ := ν) (s := Iio t) measurableSet_Iio
  rw [compl_Iio] at all
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.threshold_right
#print axioms SparseHalfSuite.Graphon.threshold_left_tail
#print axioms SparseHalfSuite.Graphon.purchase_quantile

