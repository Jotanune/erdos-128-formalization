import Rigidity_KernelMaximalBuy
import Rigidity_KernelIndependentPiece

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem rectangle_union_left (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) {s t : Set X} (sep : Disjoint s t)
    (ht : MeasurableSet t) (v : Set X) :
    rectangleBill μ W (s ∪ t) v = rectangleBill μ W s v+rectangleBill μ W t v := by
  simp only [rectangle_rows μ hm hw]
  have int := bounded_integrable μ (measurable_degree _ hm) (degree_range (μ.restrict v) hm hw)
  exact setIntegral_union sep ht int.integrableOn int.integrableOn

theorem enlarge_cost (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (B E : MeasSet X) (sep : Disjoint B.val E.val) (ind : stableSet μ W E.val) :
    rectangleBill μ W (B.val ∪ E.val) (B.val ∪ E.val)/2 =
      rectangleBill μ W B.val B.val/2 + rectangleBill μ W E.val B.val := by
  have split := rectangle_union_left μ hm hw sep E.property
  rw [split,rectangle_reverse μ sy (B.val ∪ E.val) B.val,rectangle_reverse μ sy (B.val ∪ E.val) E.val,
    split,split,rectangle_independent μ ind,rectangle_reverse μ sy E.val B.val]
  ring

theorem full_cost (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (B : MeasSet X) (mass : μ.real B.val=1/2) :
    kernelBeta μ W ≤ rectangleBill μ W B.val B.val/2 := by
  let s := fun _ : Fin 1 => B
  let u := fun _ : Fin 1 => (1:ℝ)
  have f := simple_physical μ s u (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by simp [s,u,mass])
  have b := beta_le_test μ (fun p => (hw p).1) f
  simpa [simple_cost μ hm hw,s,u] using b

theorem cheap_below_half (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (beta : 1/50 ≤ kernelBeta μ W)
    (B : MeasSet X) (cheap : cheapRegion μ W B) : μ.real B.val < 1/2 := by
  apply lt_of_le_of_ne cheap.1
  intro eq
  have p := full_cost μ hm hw B eq
  linarith only [p,cheap.2,eq,beta]

theorem maximal_stops (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (beta : 1/50≤kernelBeta μ W) (carve : exactSubmass μ)
    (B : MeasSet X) (cheap : cheapRegion μ W B)
    (maxi : ∀ T : MeasSet X,B.val ⊆ T.val → cheapRegion μ W T → μ.real T.val ≤ μ.real B.val) :
    ∀ᵐ y ∂(μ.restrict B.valᶜ), 1/10 < degree (μ.restrict B.val) W y := by
  let g := degree (μ.restrict B.val) W
  let D : MeasSet X := ⟨{y | g y≤1/10} ∩ B.valᶜ,(measurableSet_le (measurable_degree _ hm) measurable_const).inter B.property.compl⟩
  have small := cheap_below_half μ hm hw beta B cheap
  have zero : μ D.val = 0 := by
    by_contra n
    have pos : 0<μ.real D.val := ENNReal.toReal_pos n (measure_ne_top _ _)
    obtain ⟨E,ed,ind,e0,cap⟩ := small_independent_piece μ hm hw ht carve D pos (sub_pos.mpr small)
    have sep : Disjoint B.val E.val := disjoint_left.mpr fun _ b y => (ed y).2 b
    have cmp := integral_mono_ae (bounded_integrable (μ.restrict E.val) (measurable_degree _ hm)
      (degree_range (μ.restrict B.val) hm hw)) (integrable_const (1/10:ℝ))
      ((ae_restrict_mem E.property).mono fun _ y => (ed y).1)
    have c : rectangleBill μ W E.val B.val ≤ μ.real E.val*(1/10) := by
      rw [rectangle_rows μ hm hw];simpa [measureReal_restrict_apply_univ] using cmp
    let T : MeasSet X := ⟨B.val ∪ E.val,B.property.union E.property⟩
    have m : μ.real T.val=μ.real B.val+μ.real E.val := measureReal_union sep E.property
    have paid : cheapRegion μ W T := by
      refine ⟨by linarith,?_⟩
      change rectangleBill μ W (B.val ∪ E.val) (B.val ∪ E.val)/2 ≤ (μ.real T.val-2/5)/10
      rw [m,enlarge_cost μ hm hw sy B E sep ind]
      linarith only [cheap.2,c]
    have big := maxi T subset_union_left paid
    linarith
  rw [ae_iff]
  change (μ.restrict B.valᶜ) {x | ¬ 1/10<g x} = 0
  have eq : {x | ¬ 1/10<g x} = {x | g x≤1/10} := by ext x; exact not_lt
  rw [eq,Measure.restrict_apply (measurableSet_le (measurable_degree _ hm) measurable_const)]
  exact zero

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.rectangle_union_left
#print axioms SparseHalfSuite.Graphon.enlarge_cost
#print axioms SparseHalfSuite.Graphon.full_cost
#print axioms SparseHalfSuite.Graphon.cheap_below_half
#print axioms SparseHalfSuite.Graphon.maximal_stops

