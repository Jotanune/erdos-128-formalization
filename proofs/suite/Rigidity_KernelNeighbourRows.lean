import Rigidity_KernelRowPurchase

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def neighbours (W : X × X → ℝ) (x : X) := Prod.mk x ⁻¹' edges W

theorem neighbours_stable (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (hw : ∀ p,W p ∈ Icc 0 1) (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) :
    ∀ᵐ x ∂μ,stableSet μ W (neighbours W x) := by
  let reassoc : X × X × X → (X × X) × X := MeasurableEquiv.prodAssoc.symm
  have nn (p : (X × X) × X) : 0 ≤ triangleTerm W p := mul_nonneg (mul_nonneg (hw _).1 (hw _).1) (hw _).1
  have z := (integral_eq_zero_iff_of_nonneg nn (triangle_integrable μ hm hw)).mp ht
  have tr : ∀ᵐ p ∂(μ.prod (μ.prod μ)), triangleTerm W (reassoc p)=0 := by
    have mp := (measurePreserving_prodAssoc μ μ μ).symm
    exact mp.quasiMeasurePreserving.ae z
  filter_upwards [Measure.ae_ae_of_ae_prod tr] with x hx
  refine ⟨measurable_prodMk_left (measurable_edges hm),?_⟩
  filter_upwards [hx] with p hp
  intro a b
  change W (x,p.1)*W (x,p.2)*W p=0 at hp
  exact (mul_eq_zero.mp hp).resolve_left (ne_of_gt (mul_pos a b))

theorem neighbour_mass (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ} (hm : Measurable W)
    (binary : ∀ p, W p=0 ∨ W p=1) (x : X) :
    degree μ W x = μ.real (neighbours W x) := by
  have eq (y : X) : W (x,y) = shade (neighbours W x) y := by
    by_cases h : 0 < W (x,y)
    · have one := (binary (x,y)).resolve_left (ne_of_gt h)
      simp [shade,show y ∈ neighbours W x from h,one]
    · have zero := (binary (x,y)).resolve_right fun e => h (e ▸ zero_lt_one)
      simp [shade,show y ∉ neighbours W x from h,zero]
  simp only [degree,eq,shade]
  rw [integral_indicator (show MeasurableSet (neighbours W x) from measurable_prodMk_left (measurable_edges hm))]
  simp [setIntegral_const]

theorem weighted_rows (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (B D : Set X) (g : X → ℝ) (mg : Measurable g) {m : ℝ} (cap : ∀ y, g y ∈ Icc 0 m) :
    (∫ x in B,∫ y in D,W (x,y)*g y ∂μ ∂μ) = ∫ y in D,degree (μ.restrict B) W y*g y ∂μ := by
  let ν := (μ.restrict B).prod (μ.restrict D)
  have int : Integrable (fun p : X × X => W p*g p.2) ν := bounded_integrable ν (hm.mul (mg.comp measurable_snd))
    (fun p => ⟨mul_nonneg (hw p).1 (cap _).1, (mul_le_mul_of_nonneg_right (hw p).2 (cap _).1).trans (by simpa using (cap p.2).2)⟩)
  have swap : Integrable (fun p : X × X => W p.swap*g p.1) ((μ.restrict D).prod (μ.restrict B)) := int.swap
  have sy' : ∀ᵐ p ∂((μ.restrict D).prod (μ.restrict B)), W p = W p.swap := by rw [Measure.prod_restrict];exact ae_restrict_of_ae sy
  rw [←integral_prod (fun p : X × X => W p*g p.2) int,←integral_prod_swap]
  have changeKernel : (∫ p,W p.swap*g p.1 ∂((μ.restrict D).prod (μ.restrict B))) =
      ∫ p,W p*g p.1 ∂((μ.restrict D).prod (μ.restrict B)) :=
    integral_congr_ae (sy'.mono fun _ e => congrArg (·*_) e.symm)
  change (∫ p,W p.swap*g p.1 ∂((μ.restrict D).prod (μ.restrict B))) = _
  rw [changeKernel,integral_prod _ (swap.congr (sy'.mono fun _ e => congrArg (·*_) e.symm))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => integral_mul_const (g x) _

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.neighbours_stable
#print axioms SparseHalfSuite.Graphon.neighbour_mass
#print axioms SparseHalfSuite.Graphon.weighted_rows

