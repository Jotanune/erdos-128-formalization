import Rigidity_KernelAveragePurchase
import Rigidity_KernelOneRow
import Rigidity_Deletion

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem greedy_scalar {T b R cost : ℝ} (a : 2/5≤b) (bb : cost≤(b-2/5)/10)
    (cap : 2*R ≤ b*(1-2/5-b))
    (ineq : b*T ≤ b*(cost+(1/2-b)*(1/2+b)/4) + ((1/10+b/2)*R-(1/10)*(b/2)*(1-2/5-b)) +
      ((1-4*b)/4)*R - (3/4)*(2*(R/b)*R-(R/b)^2*b)) :
    T ≤ 1/50-(b-2/5)/10-3*(b-2/5)^2/16 := by
  have pos : 0<b := by linarith
  let V := (1/10+b/2)*R-(1/10)*(b/2)*(1-2/5-b)+((1-4*b)/4)*R-(3/4)*(2*(R/b)*R-(R/b)^2*b)
  have first : b*T ≤ b*((b-2/5)/10+(1/2-b)*(1/2+b)/4)+V := by
    dsimp [V]
    linarith only [ineq,mul_le_mul_of_nonneg_left bb pos.le]
  have algebra : 16*b*(b*((b-2/5)/10+(1/2-b)*(1/2+b)/4)+V) = Deletion.polynomial (2/5) b (2*R) := by
    unfold Deletion.polynomial V
    field_simp [pos.ne'];ring
  have cmp := mul_le_mul_of_nonneg_left first (show 0≤16*b by positivity)
  rw [algebra] at cmp
  have endp := (Deletion.polynomial_endpoint pos.le a cap).trans_eq (Deletion.endpoint_value b)
  have all := cmp.trans endp
  have cancel : 0<16*b^2 := by positivity
  apply (le_of_mul_le_mul_left (a := 16*b^2) _ cancel)
  calc
    _ = 16*b*(b*T) := by ring
    _ ≤ _ := all

theorem greedy_mass_rigid (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ z,W z ∈ Icc 0 1) (sy : ∀ᵐ z ∂(μ.prod μ), W z=W z.swap)
    (binary : ∀ z,W z=0 ∨ W z=1) (ht : ∫ z,triangleTerm W z ∂((μ.prod μ).prod μ)=0)
    (B D : MeasSet X) (dis : Disjoint B.val D.val) (b0 : 2/5 ≤ μ.real B.val) (b1 : μ.real B.val<1/2)
    (md : μ.real D.val=1-2/5-μ.real B.val) (price : rectangleBill μ W B.val B.val/2 ≤ (μ.real B.val-2/5)/10)
    (band : ∀ᵐ y ∂(μ.restrict D.val), degree (μ.restrict B.val) W y ∈ Icc (1/10) (μ.real B.val/2))
    (beta : 1/50 ≤ kernelBeta μ W) : μ.real B.val = 2/5 := by
  let b := μ.real B.val
  let R := rectangleBill μ W B.val D.val
  by_cases fits : ∀ᵐ x ∂(μ.restrict B.val), degree (μ.restrict D.val) W x ≤ 1/2-μ.real B.val
  · have large : 1/2-μ.real B.val<μ.real D.val := by linarith
    have q := average_purchase μ hm hw sy binary ht B D dis large band fits (R/b)
    dsimp only at q
    rw [md] at q
    have up := integral_mono_ae (bounded_integrable (μ.restrict D.val) (measurable_degree _ hm)
      (degree_range (μ.restrict B.val) hm hw)) (integrable_const _) (band.mono fun _ hy => hy.2)
    have cap : 2*R ≤ b*(1-2/5-b) := by
      have mR : (∫ y in D.val,degree (μ.restrict B.val) W y ∂μ)=R :=
        (rectangle_rows μ hm hw D.val B.val).symm.trans (rectangle_reverse μ sy B.val D.val)
      rw [mR,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,md] at up
      dsimp only [b];linarith
    have bound := greedy_scalar b0 price cap q
    linarith only [bound,beta,b0,sq_nonneg (μ.real B.val-2/5)]
  · have h := full_row μ hm hw sy binary ht B D dis b1 (band.mono fun _ hy => hy.2) fits
    have first := Deletion.first_branch (μ.real B.val)
    linarith only [h,price,beta,b0,first,sq_nonneg (μ.real B.val-2/5)]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.greedy_scalar
#print axioms SparseHalfSuite.Graphon.greedy_mass_rigid

