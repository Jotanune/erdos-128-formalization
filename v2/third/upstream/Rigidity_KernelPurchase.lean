import Rigidity_KernelQuantile

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section

def buyAt (t θ : ℝ) (p : ℝ) : ℝ :=
  (Iio t).indicator (fun _ => (1:ℝ)) p + ({t} : Set ℝ).indicator (fun _ => θ) p

theorem buy_values (t θ p : ℝ) : buyAt t θ p = if p < t then 1 else if p = t then θ else 0 := by
  by_cases lt : p < t
  · simp [buyAt,Set.indicator,lt,lt.ne]
  · by_cases eq : p = t <;> simp [buyAt,Set.indicator,lt,eq]

theorem buy_mass (ν : Measure ℝ) [IsFiniteMeasure ν] {t m : ℝ} (low : ν.real (Iio t) ≤ m)
    (hi : m ≤ ν.real (Iic t)) :
    ∃ θ ∈ Icc (0:ℝ) 1, (∫ p, buyAt t θ p ∂ν) = m := by
  have join : Iio t ∪ {t} = Iic t := by
    ext x; change x < t ∨ x = t ↔ x ≤ t
    exact ⟨fun h => h.elim le_of_lt le_of_eq,fun h => h.lt_or_eq⟩
  have dis : Disjoint (Iio t) ({t} : Set ℝ) := disjoint_singleton_right.mpr (show ¬ t < t from lt_irrefl t)
  have size := measureReal_union (μ := ν) dis (measurableSet_singleton t)
  rw [join] at size
  let d := ν.real {t}
  have d0 : 0 ≤ d := ENNReal.toReal_nonneg
  let θ := (m-ν.real (Iio t))/d
  have charge : d*θ = m-ν.real (Iio t) := by
    by_cases zero : d = 0
    · change ν.real (Iic t) = ν.real (Iio t)+d at size
      rw [zero] at size
      rw [zero,zero_mul]; linarith
    · dsimp [θ]; field_simp
  have theta : θ ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr low) d0, ?_⟩
    by_cases zero : d = 0
    · simp [θ,zero]
    · apply (div_le_one (lt_of_le_of_ne d0 (Ne.symm zero))).mpr
      change ν.real (Iic t) = ν.real (Iio t)+d at size
      linarith
  refine ⟨θ,theta,?_⟩
  unfold buyAt
  rw [integral_add ((integrable_const _).indicator measurableSet_Iio)
    ((integrable_const _).indicator (measurableSet_singleton t)),
    integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ (measurableSet_singleton t)]
  simp only [smul_eq_mul,mul_one]
  change ν.real (Iio t) + d*θ = m
  linarith

theorem buy_optimal (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) {θ : ℝ}
    {g : ℝ → ℝ} (bounds : ∀ᵐ p ∂ν, g p ∈ Icc 0 1) (ig : Integrable g ν)
    (mg : ∫ p, g p ∂ν = ∫ p, buyAt t θ p ∂ν) (igp : Integrable (fun p => p*g p) ν)
    (ibp : Integrable (fun p => p*buyAt t θ p) ν) :
    (∫ p, p*buyAt t θ p ∂ν) ≤ ∫ p, p*g p ∂ν := by
  have ib : Integrable (buyAt t θ) ν := ((integrable_const _).indicator measurableSet_Iio).add
    ((integrable_const _).indicator (measurableSet_singleton t))
  have cmp : (fun p => p*buyAt t θ p-t*buyAt t θ p) ≤ᵐ[ν] fun p => p*g p-t*g p := by
    filter_upwards [bounds] with p b
    rw [buy_values]
    rcases lt_trichotomy p t with lp|eq|gt
    · rw [if_pos lp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr lp.le) (sub_nonneg.mpr b.2)]
    · subst p; simp
    · rw [if_neg (not_lt.mpr gt.le),if_neg gt.ne']
      nlinarith only [mul_nonneg (sub_nonneg.mpr gt.le) b.1]
  have total := integral_mono_ae (ibp.sub (ib.const_mul t)) (igp.sub (ig.const_mul t)) cmp
  change (∫ p, p*buyAt t θ p-t*buyAt t θ p ∂ν) ≤ ∫ p, p*g p-t*g p ∂ν at total
  simp only [integral_sub ibp (ib.const_mul t),integral_sub igp (ig.const_mul t),
    integral_const_mul,mg] at total
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.buy_values
#print axioms SparseHalfSuite.Graphon.buy_mass
#print axioms SparseHalfSuite.Graphon.buy_optimal

