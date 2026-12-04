import Rigidity_KernelCutDistance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def levelMeasure : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure levelMeasure where
  measure_univ := by simp [levelMeasure,Real.volume_Icc]

theorem threshold_length {a : ℝ} (ha : a ∈ Icc 0 1) :
    levelMeasure.real (Icc 0 a) = a := by
  rw [levelMeasure,measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc le_rfl ha.2),Real.volume_real_Icc_of_le ha.1,sub_zero]

def gate (f g : X → ℝ) : Set ((X × X) × (ℝ × ℝ)) :=
  {z | z.2.1 ∈ Icc 0 (f z.1.1) ∧ z.2.2 ∈ Icc 0 (g z.1.2)}

theorem measurable_gate {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (gate f g) := by
  have u : Measurable (fun z : (X × X) × (ℝ × ℝ) => z.2.1) := measurable_fst.comp measurable_snd
  have v : Measurable (fun z : (X × X) × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
  have a : Measurable (fun z : (X × X) × (ℝ × ℝ) => f z.1.1) := hf.comp (measurable_fst.comp measurable_fst)
  have b : Measurable (fun z : (X × X) × (ℝ × ℝ) => g z.1.2) := hg.comp (measurable_snd.comp measurable_fst)
  exact ((measurableSet_le measurable_const u).inter (measurableSet_le u a)).inter
    ((measurableSet_le measurable_const v).inter (measurableSet_le v b))

def levelSet (f : X → ℝ) (u : ℝ) : Set X := {x | u ∈ Icc 0 (f x)}

theorem measurable_levelSet {f : X → ℝ} (hf : Measurable f) (u : ℝ) : MeasurableSet (levelSet f u) := by
  have const : MeasurableSet {_x : X | (0:ℝ) ≤ u} := by
    by_cases h : 0 ≤ u <;> simp [h]
  exact const.inter (measurableSet_le measurable_const hf)

theorem layer_formula (μ : Measure X) [IsFiniteMeasure μ] {F : X × X → ℝ} (int : Integrable F (μ.prod μ))
    {f g : X → ℝ} (mf : Measurable f) (mg : Measurable g) (bf : ∀ x, f x ∈ Icc 0 1) (bg : ∀ x, g x ∈ Icc 0 1) :
    (∫ p, F p * (f p.1*g p.2) ∂(μ.prod μ)) =
      ∫ u, ∫ p in levelSet f u.1 ×ˢ levelSet g u.2, F p ∂(μ.prod μ) ∂(levelMeasure.prod levelMeasure) := by
  let ν := levelMeasure.prod levelMeasure
  let h := (gate f g).indicator (fun z : (X × X) × (ℝ × ℝ) => F z.1)
  have base : Integrable (fun z : (X × X) × (ℝ × ℝ) => F z.1) ((μ.prod μ).prod ν) := by
    simpa only [mul_one] using int.mul_prod (integrable_const (μ := ν) (1 : ℝ))
  have ih := base.indicator (measurable_gate mf mg)
  have fixedP p : (∫ u, h (p,u) ∂ν) = F p * (f p.1*g p.2) := by
    let r := Icc 0 (f p.1) ×ˢ Icc 0 (g p.2)
    have mr : MeasurableSet r := measurableSet_Icc.prod measurableSet_Icc
    have eq (u : ℝ × ℝ) : h (p,u) = r.indicator (fun _ => F p) u := by
      classical
      by_cases inside : u ∈ r
      · exact (indicator_of_mem (show (p,u) ∈ gate f g from inside) _).trans (indicator_of_mem inside (fun _ => F p)).symm
      · exact (indicator_of_notMem (show (p,u) ∉ gate f g from inside) _).trans (indicator_of_notMem inside _).symm
    simp_rw [eq]
    rw [integral_indicator_const _ mr,smul_eq_mul]
    change (levelMeasure.prod levelMeasure).real (Icc 0 (f p.1) ×ˢ Icc 0 (g p.2)) * F p = _
    rw [measureReal_prod_prod,threshold_length (bf _),threshold_length (bg _),mul_comm]
  have fixedU u : (∫ p, h (p,u) ∂(μ.prod μ)) = ∫ p in levelSet f u.1 ×ˢ levelSet g u.2, F p ∂(μ.prod μ) := by
    have mr := (measurable_levelSet mf u.1).prod (measurable_levelSet mg u.2)
    rw [← integral_indicator mr]
    rfl
  calc
    _ = ∫ p, ∫ u, h (p,u) ∂ν ∂(μ.prod μ) := integral_congr_ae (Eventually.of_forall fun p => (fixedP p).symm)
    _ = ∫ z, h z ∂((μ.prod μ).prod ν) := (integral_prod h ih).symm
    _ = ∫ u, ∫ p, h (p,u) ∂(μ.prod μ) ∂ν := integral_prod_symm h ih
    _ = _ := integral_congr_ae (Eventually.of_forall fixedU)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.threshold_length
#print axioms SparseHalfSuite.Graphon.measurable_gate
#print axioms SparseHalfSuite.Graphon.measurable_levelSet
#print axioms SparseHalfSuite.Graphon.layer_formula

