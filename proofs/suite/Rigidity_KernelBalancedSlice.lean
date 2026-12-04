import Rigidity_KernelAveragePurchase

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At independence mass two fifths, any balanced slice satisfying the row constraints
gives a strict saving unless the core--slice integral is exactly one twenty-fifth. -/
theorem balanced_slice_saving (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (A D : MeasSet X) (dis : Disjoint A.val D.val) (stable : stableSet μ W A.val)
    (ma : μ.real A.val=2/5) (md : μ.real D.val=1/5)
    (band : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict A.val) W y ∈ Icc (1/10) (1/5))
    (fits : ∀ᵐ x ∂(μ.restrict A.val), degree (μ.restrict D.val) W x ≤ 1/10) :
    kernelBeta μ W ≤ 1/50-(75/64)*(2*rectangleBill μ W A.val D.val-2/25)^2 := by
  let R := rectangleBill μ W A.val D.val
  have large : 1/2-μ.real A.val<μ.real D.val := by rw [ma,md];norm_num
  have bd : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict A.val) W y ∈ Icc (1/10) (μ.real A.val/2) := by
    rw [ma,show (2/5:ℝ)/2=1/5 by norm_num];exact band
  have f : ∀ᵐ x ∂(μ.restrict A.val),degree (μ.restrict D.val) W x ≤ 1/2-μ.real A.val := by
    rw [ma,show (1/2:ℝ)-2/5=1/10 by norm_num];exact fits
  have bound := average_purchase μ hm hw sy binary ht A D dis large bd f (5*R/2)
  dsimp only at bound
  rw [ma,md,rectangle_independent μ stable] at bound
  dsimp only [R] at bound
  linarith only [bound]

theorem balanced_slice_rigid (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (A D : MeasSet X) (dis : Disjoint A.val D.val) (stable : stableSet μ W A.val)
    (ma : μ.real A.val=2/5) (md : μ.real D.val=1/5)
    (band : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict A.val) W y ∈ Icc (1/10) (1/5))
    (fits : ∀ᵐ x ∂(μ.restrict A.val), degree (μ.restrict D.val) W x ≤ 1/10)
    (beta : 1/50 ≤ kernelBeta μ W) :
    rectangleBill μ W A.val D.val=1/25 ∧
      ∀ᵐ y ∂(μ.restrict D.val),degree (μ.restrict A.val) W y=1/5 := by
  have bound := balanced_slice_saving μ hm hw sy binary ht A D dis stable ma md band fits
  let R := rectangleBill μ W A.val D.val
  have z : (2*R-2/25)^2=0 := by
    change kernelBeta μ W ≤ 1/50-(75/64)*(2*R-2/25)^2 at bound
    linarith only [sq_nonneg (2*R-2/25),bound,beta]
  have target : R=1/25 := by have v := sq_eq_zero_iff.mp z; linarith
  refine ⟨target,?_⟩
  let ν := μ.restrict D.val
  let g := degree (μ.restrict A.val) W
  have ig : Integrable g ν := bounded_integrable ν (measurable_degree _ hm) (degree_range _ hm hw)
  have cost : (∫ y,g y ∂ν)=1/25 :=
    (rectangle_rows μ hm hw D.val A.val).symm.trans ((rectangle_reverse μ sy A.val D.val).trans target)
  have int : Integrable (fun y => 1/5-g y) ν := (integrable_const _).sub ig
  have zero : (∫ y,1/5-g y ∂ν)=0 := by
    rw [integral_sub (integrable_const _) ig,integral_const,smul_eq_mul,cost]
    simp only [ν,measureReal_restrict_apply_univ,md];norm_num
  have non : 0 ≤ᵐ[ν] (fun y => 1/5-g y) := band.mono fun _ hy => sub_nonneg.mpr hy.2
  have ae := (integral_eq_zero_iff_of_nonneg_ae non int).mp zero
  exact ae.mono fun y v => (sub_eq_zero.mp v).symm

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.balanced_slice_saving
#print axioms SparseHalfSuite.Graphon.balanced_slice_rigid

