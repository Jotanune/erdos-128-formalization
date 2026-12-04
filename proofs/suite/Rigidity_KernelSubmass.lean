import Rigidity_KernelHighRegion
import Rigidity_KernelLayers

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section

/-- A bounded real coordinate with null fibres supplies measurable pieces of every
prescribed mass, even after restricting to an arbitrary measurable set. -/
theorem coordinate_submass {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → ℝ) (mk : Measurable k) (lo : ∀ᵐ x ∂μ,0<k x) (hi : ∀ᵐ x ∂μ,k x≤1)
    (null : ∀ t, μ (k ⁻¹' {t})=0) : exactSubmass μ := by
  intro S m room
  rcases room.1.eq_or_lt with z|positive
  · exact ⟨⟨∅,MeasurableSet.empty⟩,empty_subset _,by simp [←z]⟩
  let ν := μ.restrict S.val
  let δ := ν.map k
  have mapped {U : Set ℝ} (h : MeasurableSet U) : δ.real U = ν.real (k ⁻¹' U) :=
    congrArg ENNReal.toReal (Measure.map_apply mk h)
  have no : δ.real (Iic 0)=0 := by
    rw [mapped measurableSet_Iic]
    have ae : ∀ᵐ x ∂ν,x ∉ k ⁻¹' Iic 0 := (ae_restrict_of_ae (s := S.val) lo).mono fun _ h => not_le.mpr h
    have q : ν (k ⁻¹' Iic 0)=0 := by simpa [ae_iff] using ae
    simp [Measure.real,q]
  have yes : δ.real (Iic 1)=μ.real S.val := by
    rw [mapped measurableSet_Iic]
    have fullSet : (k ⁻¹' Iic 1) =ᵐ[ν] (univ : Set X) := (ae_restrict_of_ae (s := S.val) hi).mono fun _ h => propext ⟨fun _ => trivial,fun _ => h⟩
    rw [show ν.real (k ⁻¹' Iic 1)=ν.real univ from congrArg ENNReal.toReal (measure_congr fullSet),measureReal_restrict_apply_univ]
  obtain ⟨t,_,_,lower,upper⟩ := purchase_quantile δ no positive (room.2.trans_eq yes.symm)
  have point : δ.real {t}=0 := by
    rw [mapped (measurableSet_singleton t)]
    have n : ν (k ⁻¹' {t})=0 := le_antisymm ((Measure.restrict_le_self (μ := μ) (s := S.val) _).trans_eq (null t)) (zero_le _)
    simp [Measure.real,n]
  have same := measureReal_diff (μ := δ) (Iio_subset_Iic_self (a := t)) measurableSet_Iio
  rw [Iic_diff_Iio_same,point] at same
  have exactM : δ.real (Iic t)=m := by linarith
  let D := k ⁻¹' Iic t
  have hd : MeasurableSet D := mk measurableSet_Iic
  refine ⟨⟨D ∩ S.val,hd.inter S.property⟩,inter_subset_right,?_⟩
  exact ((measureReal_restrict_apply hd).symm.trans (mapped measurableSet_Iic).symm).trans exactM

theorem unit_interval_submass : exactSubmass levelMeasure := by
  have all : ∀ᵐ x ∂levelMeasure, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have zero : ∀ᵐ x ∂levelMeasure,x ≠ (0:ℝ) := by
    change ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1),x ≠ 0
    exact ae_restrict_of_ae (by simp [ae_iff])
  apply coordinate_submass levelMeasure id measurable_id
  · filter_upwards [all,zero] with x hx no;exact lt_of_le_of_ne hx.1 (Ne.symm no)
  · exact all.mono fun _ h => h.2
  · intro t
    change (volume.restrict (Icc (0:ℝ) 1)) ({t} : Set ℝ)=0
    simp

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.coordinate_submass
#print axioms SparseHalfSuite.Graphon.unit_interval_submass

