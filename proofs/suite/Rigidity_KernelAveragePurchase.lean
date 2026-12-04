import Rigidity_KernelMomentBounds
import Rigidity_KernelRowFamily

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem integrable_charge (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (B D : Set X) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable (neighbourCharge μ W B D) ν := by
  let g := degree (μ.restrict B) W
  let K := fun p : X × X => W p*g p.2
  have mg := measurable_degree (μ.restrict B) hm
  have cap := degree_range (μ.restrict B) hm hw
  have iK : Integrable K (ν.prod (μ.restrict D)) :=
    bounded_integrable _ (hm.mul (mg.comp measurable_snd)) (fun p =>
      ⟨mul_nonneg (hw p).1 (cap _).1,(mul_le_mul_of_nonneg_right (hw p).2 (cap _).1).trans (by simpa using (cap p.2).2)⟩)
  exact iK.integral_prod_left

/-- R is the once-oriented integral from B to D. The tangent may be chosen
after observing this integral, so no division by a zero mass occurs here. -/
theorem average_purchase (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (B D : MeasSet X) (dis : Disjoint B.val D.val) (large : 1/2-μ.real B.val < μ.real D.val)
    {l : ℝ} (band : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict B.val) W y ∈ Icc l (μ.real B.val/2))
    (fits : ∀ᵐ x ∂(μ.restrict B.val), degree (μ.restrict D.val) W x ≤ 1/2-μ.real B.val) (t : ℝ) :
    let b := μ.real B.val
    let d := μ.real D.val
    let R := rectangleBill μ W B.val D.val
    b*kernelBeta μ W ≤ b*(rectangleBill μ W B.val B.val/2+(1/2-b)*(1/2+b)/4) +
      ((l+b/2)*R-l*(b/2)*d) + ((1-4*b)/4)*R - (3/4)*(2*t*R-t^2*b) := by
  let b := μ.real B.val
  let d := μ.real D.val
  let R := rectangleBill μ W B.val D.val
  let e := degree (μ.restrict D.val) W
  let g := degree (μ.restrict B.val) W
  let h := neighbourCharge μ W B.val D.val
  have bill := purchased_rows μ hm hw sy binary ht B D dis large (band.mono fun _ hy => hy.2)
  have pay : ∀ᵐ x ∂(μ.restrict B.val),kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2+h x+
      (1/2-b-e x)*(1/2+b+3*e x)/4 := by
    filter_upwards [ae_restrict_of_ae (s := B.val) bill,fits] with x p f
    exact p f
  have cmp := average_quadratic (μ.restrict B.val) (measurable_degree _ hm) (degree_range _ hm hw)
    (integrable_charge μ hm hw B.val D.val _) pay
  have upper := chord_moment (μ.restrict D.val) (measurable_degree _ hm) (degree_range _ hm hw) band
  have lower := tangent_moment (μ.restrict B.val) (measurable_degree (μ.restrict D.val) hm) (degree_range (μ.restrict D.val) hm hw) t
  have muE : (∫ x in B.val,e x ∂μ) = R := (rectangle_rows μ hm hw B.val D.val).symm
  have muG : (∫ x in D.val,g x ∂μ) = R := (rectangle_rows μ hm hw D.val B.val).symm.trans (rectangle_reverse μ sy B.val D.val)
  have moment : (∫ x in B.val,h x ∂μ) = ∫ y in D.val,(g y)^2 ∂μ := charge_moment μ hm hw sy B.val D.val
  change _ ≤ _+(∫ x in B.val,h x ∂μ)+_*(∫ x in B.val,e x ∂μ)-_*(∫ x in B.val,(e x)^2 ∂μ) at cmp
  change (∫ y in D.val,(g y)^2 ∂μ) ≤ _*(∫ y in D.val,g y ∂μ)-_ at upper
  change 2*t*(∫ x in B.val,e x ∂μ)-_ ≤ ∫ x in B.val,(e x)^2 ∂μ at lower
  rw [measureReal_restrict_apply_univ,muE,moment] at cmp
  rw [measureReal_restrict_apply_univ,muG] at upper
  rw [measureReal_restrict_apply_univ,muE] at lower
  dsimp only
  dsimp only [b,d,R] at *
  linarith only [cmp,upper,lower]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.integrable_charge
#print axioms SparseHalfSuite.Graphon.average_purchase

