import Rigidity_KernelNeighbourRows

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem square_integrable (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℝ} (mg : Measurable g)
    {m : ℝ} (cap : ∀ x,g x ∈ Icc 0 m) : Integrable (fun x => (g x)^2) ν := by
  apply bounded_integrable ν (mg.pow_const 2) (b := m*m)
  intro x;rw [pow_two]
  exact ⟨mul_nonneg (cap x).1 (cap x).1,mul_le_mul (cap x).2 (cap x).2 (cap x).1 ((cap x).1.trans (cap x).2)⟩

theorem tangent_moment (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℝ} (mg : Measurable g)
    {m : ℝ} (cap : ∀ x,g x ∈ Icc 0 m) (t : ℝ) :
    2*t*(∫ x,g x ∂ν) - t^2*ν.real univ ≤ ∫ x,(g x)^2 ∂ν := by
  have ig := bounded_integrable ν mg cap
  have i2 := square_integrable ν mg cap
  have cmp := integral_mono ((ig.const_mul (2*t)).sub (integrable_const (t^2))) i2
    (fun x => show 2*t*g x-t^2 ≤ (g x)^2 from by nlinarith only [sq_nonneg (g x-t)])
  change (∫ x,2*t*g x-t^2 ∂ν) ≤ _ at cmp
  rw [integral_sub (ig.const_mul (2*t)) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul] at cmp
  linarith

theorem chord_moment (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℝ} (mg : Measurable g)
    {m : ℝ} (cap : ∀ x,g x ∈ Icc 0 m) {l h : ℝ} (band : ∀ᵐ x ∂ν, g x ∈ Icc l h) :
    (∫ x,(g x)^2 ∂ν) ≤ (l+h)*(∫ x,g x ∂ν)-l*h*ν.real univ := by
  have ig := bounded_integrable ν mg cap
  have cmp := integral_mono_ae (square_integrable ν mg cap) ((ig.const_mul (l+h)).sub (integrable_const (l*h)))
    (band.mono fun x hx => show (g x)^2 ≤ (l+h)*g x-l*h from by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
  change _ ≤ ∫ x,(l+h)*g x-l*h ∂ν at cmp
  rw [integral_sub (ig.const_mul _) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul] at cmp
  linarith

/-- Integrating the rowwise three-part purchase retains the exact quadratic term. -/
theorem average_quadratic (ν : Measure X) [IsFiniteMeasure ν] {g h : X → ℝ}
    (mg : Measurable g) {m : ℝ} (cap : ∀ x,g x ∈ Icc 0 m) (ih : Integrable h ν)
    {b k T : ℝ} (upper : ∀ᵐ x ∂ν, T ≤ k+h x+(1/2-b-g x)*(1/2+b+3*g x)/4) :
    ν.real univ*T ≤ ν.real univ*(k+(1/2-b)*(1/2+b)/4) + (∫ x,h x ∂ν) +
      ((1-4*b)/4)*(∫ x,g x ∂ν) - (3/4)*(∫ x,(g x)^2 ∂ν) := by
  let c := k+(1/2-b)*(1/2+b)/4
  let s := (1-4*b)/4
  have ig := bounded_integrable ν mg cap
  have i2 := square_integrable ν mg cap
  have bound : ∀ᵐ x ∂ν, T ≤ c+h x+s*g x-(3/4)*(g x)^2 := upper.mono fun x h => h.trans_eq (by dsimp [c,s];ring)
  have ich : Integrable (fun x => c+h x) ν := (integrable_const c).add ih
  have ihg : Integrable (fun x => c+h x+s*g x) ν := ich.add (ig.const_mul s)
  have cmp := integral_mono_ae (integrable_const T) (ihg.sub (i2.const_mul (3/4))) bound
  change (∫ _,T ∂ν) ≤ ∫ x,c+h x+s*g x-(3/4)*(g x)^2 ∂ν at cmp
  rw [integral_sub ihg (i2.const_mul _),integral_add ich (ig.const_mul _),
    integral_add (integrable_const c) ih,integral_const_mul,integral_const_mul,integral_const,integral_const,
    smul_eq_mul,smul_eq_mul] at cmp
  exact cmp

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.square_integrable
#print axioms SparseHalfSuite.Graphon.tangent_moment
#print axioms SparseHalfSuite.Graphon.chord_moment
#print axioms SparseHalfSuite.Graphon.average_quadratic

