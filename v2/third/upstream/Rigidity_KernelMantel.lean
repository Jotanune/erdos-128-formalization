import Rigidity_KernelDegrees

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Weighted Mantel for a bounded kernel on any finite measure space. Restricting or
reweighting the vertex measure gives the residual estimate in the neighborhood purchase. -/
theorem weighted_mantel (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0) :
    (∫ p, W p ∂(μ.prod μ))/2 ≤ (μ.real univ)^2/4 := by
  let m := μ.real univ
  let d := degree μ W
  have limits := degree_range μ hm hw
  have md := measurable_degree μ hm
  have iW := bounded_integrable (μ.prod μ) hm hw
  have id := bounded_integrable μ md limits
  have im : 0 ≤ m := ENNReal.toReal_nonneg
  have ints (π : X × X → X) (mπ : Measurable π) :
      Integrable (fun p => W p*d (π p)) (μ.prod μ) := by
    apply bounded_integrable _ (hm.mul (md.comp mπ)) (b := m)
    intro p
    refine ⟨mul_nonneg (hw p).1 (limits _).1,?_⟩
    exact (mul_le_mul_of_nonneg_right (hw p).2 (limits _).1).trans (by simpa using (limits (π p)).2)
  have first := ints Prod.fst measurable_fst
  have second := ints Prod.snd measurable_snd
  have row : (∫ p, W p*d p.1 ∂(μ.prod μ)) = ∫ x, d x*d x ∂μ := by
    rw [integral_prod _ first]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => integral_mul_const (d x) (fun y => W (x,y))
  have col : (∫ p, W p*d p.2 ∂(μ.prod μ)) = ∫ p, W p*d p.1 ∂(μ.prod μ) := by
    rw [← integral_prod_swap (μ := μ) (ν := μ) (fun p => W p*d p.1)]
    exact integral_congr_ae (sy.mono fun _ eq => congrArg (·*_) eq)
  have sum : (∫ p, W p ∂(μ.prod μ)) = ∫ x, d x ∂μ := integral_prod _ iW
  have cmp : (fun p : X × X => W p*d p.1+W p*d p.2) ≤ᵐ[μ.prod μ] fun p => W p*m := by
    filter_upwards [edge_degree_sum μ hm hw ht] with p edge
    by_cases pos : 0 < W p
    · rw [← mul_add];exact mul_le_mul_of_nonneg_left (edge pos) (hw p).1
    · simp [le_antisymm (not_lt.mp pos) (hw p).1]
  have up := integral_mono_ae (first.add second) (iW.mul_const m) cmp
  change (∫ p, W p*d p.1+W p*d p.2 ∂(μ.prod μ)) ≤ ∫ p,W p*m ∂(μ.prod μ) at up
  rw [integral_add first second,col,row,integral_mul_const,sum] at up
  have id2 : Integrable (fun x => d x*d x) μ :=
    bounded_integrable μ (md.mul md) (fun x => ⟨mul_nonneg (limits x).1 (limits x).1,
      mul_le_mul (limits x).2 (limits x).2 (limits x).1 im⟩)
  have lin := integral_mono (id.mul_const m) (id2.add (integrable_const (m^2/4)))
    (fun x => show d x*m ≤ d x*d x+m^2/4 from by nlinarith only [sq_nonneg (d x-m/2)])
  change (∫ x,d x*m ∂μ) ≤ ∫ x,d x*d x+m^2/4 ∂μ at lin
  rw [integral_mul_const,integral_add id2 (integrable_const _), integral_const,smul_eq_mul] at lin
  change _ ≤ _ + m*(m^2/4) at lin
  rw [sum]
  change (∫ x, d x ∂μ)/2 ≤ m^2/4
  rcases im.eq_or_lt with zero|positive
  · have vanish : ∀ x, d x=0 := fun x => le_antisymm ((limits x).2.trans_eq zero.symm) (limits x).1
    simp [vanish,←zero]
  · by_contra! h
    nlinarith only [up,lin,mul_pos positive (sub_pos.mpr h)]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.weighted_mantel

