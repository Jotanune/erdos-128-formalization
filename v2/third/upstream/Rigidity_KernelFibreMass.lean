import Rigidity_KernelRectangles

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
variable {X : Type} [MeasurableSpace X]

def outsideFibre (μ : Measure X) {W : X × X → ℝ} (hm : Measurable W) (A : Set X)
    (s : MeasSet X) : Set X :=
  Aᶜ ∩ {x | sectionTrace (μ.restrict A) (measurable_edges hm) x = traceOf (μ.restrict A) s}

theorem fibre_sections (μ : Measure X) {W : X × X → ℝ} (hm : Measurable W)
    {A : Set X} (hA : MeasurableSet A) (s : MeasSet X) {x : X} (hx : x ∈ outsideFibre μ hm A s) :
    ∀ᵐ z ∂μ, z ∈ A → (0 < W (x,z) ↔ z ∈ s.val) := by
  have eq : (Prod.mk x ⁻¹' edges W) =ᵐ[μ.restrict A] s.val := Quotient.exact hx.2
  exact (ae_restrict_iff' hA).mp (eq.mono fun _ h => Iff.of_eq h)

/-- The fibre and the part of the independent set missing its trace form an independent set. -/
theorem fibre_with_complement (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (s : MeasSet X) (sub : s.val ⊆ A) (positive : μ s.val ≠ 0) :
    stableSet μ W (outsideFibre μ hm A s ∪ (A \ s.val)) := by
  let F := outsideFibre μ hm A s
  let V := A \ s.val
  have hF : MeasurableSet F := ind.1.compl.inter (measurable_fibre _ _ _)
  have hV : MeasurableSet V := ind.1.diff s.property
  have cross : noEdges μ W F V := by
    apply (noEdges_sections μ hm hF hV).mpr
    apply Eventually.of_forall
    intro x
    by_cases inF : x ∈ F
    · filter_upwards [fibre_sections μ hm ind.1 s inF] with y hy
      exact fun _ hv edge => hv.2 ((hy hv.1).mp edge)
    · exact Eventually.of_forall fun _ h => False.elim (inF h)
  have inside : noEdges μ W F F := by
    filter_upwards [disjoint_neighbors μ hm hw ht] with p dis
    intro x y e
    have empty : ∀ᵐ z ∂μ, z ∉ s.val := by
      filter_upwards [fibre_sections μ hm ind.1 s x, fibre_sections μ hm ind.1 s y, dis e]
        with z hx hy no
      exact fun hz => no ⟨(hx (sub hz)).mpr hz,(hy (sub hz)).mpr hz⟩
    exact positive (by simpa [ae_iff] using empty)
  have old : noEdges μ W V V := ind.2.mono fun p h x y e => (ne_of_gt e) (h x.1 y.1)
  exact independent_union μ (fun p => (hw p).1) hF hV inside cross (noEdges_swap μ sy cross) old

theorem fibre_mass_le (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1)
    (sy : ∀ᵐ p ∂(μ.prod μ), W p = W p.swap)
    (ht : ∫ p, triangleTerm W p ∂((μ.prod μ).prod μ) = 0)
    {A : Set X} (ind : stableSet μ W A) (maximum : ∀ S, stableSet μ W S → μ.real S ≤ μ.real A)
    (s : MeasSet X) (sub : s.val ⊆ A) (positive : μ s.val ≠ 0) :
    μ.real (outsideFibre μ hm A s) ≤ μ.real s.val := by
  have stable := fibre_with_complement μ hm hw sy ht ind s sub positive
  have bound := maximum _ stable
  have dis : Disjoint (outsideFibre μ hm A s) (A \ s.val) := disjoint_left.mpr fun _ h k => h.1 k.1
  rw [measureReal_union dis (ind.1.diff s.property),measureReal_diff sub s.property] at bound
  linarith

end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.fibre_sections
#print axioms SparseHalfSuite.Graphon.fibre_with_complement
#print axioms SparseHalfSuite.Graphon.fibre_mass_le

