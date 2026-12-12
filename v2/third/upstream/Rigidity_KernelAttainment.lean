import Rigidity_SetwiseSquare
import Rigidity_NullSupport
import Rigidity_KernelClassification

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- On any probability space, the supremum of masses of measurable independent
sets of a measurable kernel is attained. The witness is the measure-theoretic
support of a setwise limit of a maximizing sequence. -/
theorem independence_attained (μ : Measure X) [IsProbabilityMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) : ∃ A : MeasSet X, stableSet μ W A.val ∧ μ.real A.val=kernelAlpha μ W := by
  classical
  let V := μ.real '' {D | stableSet μ W D}
  have empty : stableSet μ W ∅ := ⟨MeasurableSet.empty,by simp⟩
  have ne : V.Nonempty := ⟨_, ∅,empty,rfl⟩
  have bd : BddAbove V := by
    refine ⟨1,?_⟩
    rintro _ ⟨D,_,rfl⟩
    simpa using measureReal_mono (μ := μ) (subset_univ D)
  obtain ⟨u,_,conv,mem⟩ := exists_seq_tendsto_sSup ne bd
  choose D independent mass using mem
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν,le,one,two⟩ := restriction_square_limit μ D U
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (le univ) (measure_lt_top μ univ)⟩
  have total : ν.real univ = kernelAlpha μ W := by
    apply tendsto_nhds_unique (one univ MeasurableSet.univ)
    simpa only [measureReal_restrict_apply_univ,mass] using conv.mono_left (Ultrafilter.of_le atTop)
  let N := {p : X × X | W p ≠ 0}
  have mn : MeasurableSet N := (measurableSet_singleton (0:ℝ) |> hm).compl
  have null (n : ℕ) : ((μ.prod μ).restrict (D n ×ˢ D n)).real N=0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).2
    apply ae_iff.mp
    apply (ae_restrict_iff' ((independent n).1.prod (independent n).1)).2
    filter_upwards [(independent n).2] with p hp hbox
    exact hp hbox.1 hbox.2
  have limitZero : (ν.prod ν).real N=0 := by
    apply tendsto_nhds_unique (two N mn)
    simpa only [null] using (tendsto_const_nhds (f := (U : Filter ℕ)) (x := (0:ℝ)))
  obtain ⟨B,ac,large⟩ := null_support μ le
  have ae : ∀ᵐ p ∂((μ.restrict B.val).prod (μ.restrict B.val)), W p=0 :=
    ae_iff.mpr ((ac.prod ac) ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp limitZero))
  rw [Measure.prod_restrict,ae_restrict_iff' (B.property.prod B.property)] at ae
  have good : stableSet μ W B.val := ⟨B.property,ae.mono fun _ h h₁ h₂ => h ⟨h₁,h₂⟩⟩
  exact ⟨B,good,(independent_le_alpha μ good).antisymm (total ▸ large)⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.independence_attained

