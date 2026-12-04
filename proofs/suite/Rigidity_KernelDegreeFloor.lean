import Rigidity_KernelLowSlice

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

theorem extremal_binary_floor (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (bin : ∀ p,W p=0 ∨ W p=1) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50≤kernelBeta μ W) :
    ∀ᵐ x ∂(μ.restrict A.valᶜ),1/5 ≤ degree (μ.restrict A.val) W x := by
  let L := lowRegion μ W A.val
  let C := cheapShore μ W A.val
  let g := degree (μ.restrict A.val) W
  have first := initial_floor μ hm hw sy ht bin carve alpha beta A ia mass
  have zero : μ L=0 := by
    by_contra n
    have non : 0<μ.real L := ENNReal.toReal_pos n (measure_ne_top _ _)
    obtain ⟨D,inside,md,positive,flat⟩ := make_low_slice μ hm hw sy ht bin carve A ia mass alpha beta non
    have out : D.val ⊆ A.valᶜ := fun _ h => (inside h).1
    have band : ∀ᵐ y ∂(μ.restrict D.val), g y ∈ Icc (1/10) (1/5) := by
      filter_upwards [first.filter_mono (ae_mono (Measure.restrict_mono_set μ out)),ae_restrict_mem D.property] with y low d
      exact ⟨low.le,(inside d).2⟩
    have eq := (balanced_slice_rigid μ hm hw sy bin ht A D (disjoint_left.mpr fun _ a d => out d a)
      ia mass md band flat beta).2
    have off : ∀ᵐ y ∂μ,y ∉ D.val ∩ L := ((ae_restrict_iff' D.property).mp eq).mono fun _ h q =>
      (ne_of_lt q.2.2) (h q.1)
    have z : μ (D.val ∩ L)=0 := by simpa [ae_iff] using off
    change 0<μ.real (D.val ∩ L) at positive
    simp [Measure.real,z] at positive
  have off : ∀ᵐ y ∂μ,y ∉ L := by simpa [ae_iff] using zero
  exact (ae_restrict_iff' A.property.compl).mpr (off.mono fun _ h a => not_lt.mp fun low => h ⟨a,low⟩)

theorem extremal_trace_floor (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (sy : ∀ᵐ p ∂(μ.prod μ), W p=W p.swap)
    (ht : ∫ p,triangleTerm W p ∂((μ.prod μ).prod μ)=0) (carve : exactSubmass μ)
    (A : MeasSet X) (ia : stableSet μ W A.val) (mass : μ.real A.val=2/5)
    (alpha : ∀ S,stableSet μ W S → μ.real S ≤ 2/5) (beta : 1/50≤kernelBeta μ W) :
    ∀ᵐ x ∂(μ.restrict A.valᶜ),1/5 ≤ (μ.restrict A.val).real (neighbours W x) := by
  let U := supportKernel W
  obtain ⟨um,ub,_,zero⟩ := support_data hm hw
  have char (p : X × X) : U p=if 0<W p then 1 else 0 := by
    classical
    by_cases h : 0<W p <;> simp [U,supportKernel,edges,h,Set.indicator]
  have binary (p) : U p=0 ∨ U p=1 := by rw [char]; split <;> simp
  have us : ∀ᵐ p ∂(μ.prod μ),U p=U p.swap := sy.mono fun p h => by rw [char,char,h]
  have maxA (S) (s : stableSet μ U S) := alpha S ((support_independent μ hm hw S).mp s)
  have f := extremal_binary_floor μ um ub us (support_triangle μ hm hw ht) binary carve A
    ((support_independent μ hm hw _).mpr ia) mass maxA (beta.trans (support_beta μ hm hw))
  have same (x) : neighbours U x=neighbours W x := by
    ext y;change 0<U (x,y) ↔ 0<W (x,y)
    rw [char];by_cases h : 0<W (x,y) <;> simp [h]
  exact f.mono fun x h => h.trans_eq ((neighbour_mass _ um binary x).trans (congrArg _ (same x)))

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.extremal_binary_floor
#print axioms SparseHalfSuite.Graphon.extremal_trace_floor

