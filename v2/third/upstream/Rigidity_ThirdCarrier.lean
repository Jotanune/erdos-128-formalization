import Rigidity_KernelCutAlpha
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- At a saturated independence mass, the limiting submeasure itself is
restriction to a maximum independent set, on all measurable tests. -/
theorem saturated_carrier (μ : Measure X) [IsProbabilityMeasure μ] {ν : Measure X} (dom : ν≤μ)
    {W : X×X→ℝ} (zero : ∀ᵐ p ∂(ν.prod ν),W p=0)
    (sat : kernelAlpha μ W≤ν.real univ) :
    ∃ B : MeasSet X,stableSet μ W B.val ∧ μ.real B.val=kernelAlpha μ W ∧ ν=μ.restrict B.val := by
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (dom univ) (measure_lt_top μ univ)⟩
  let ok (S : MeasSet X) := ν S.val=0
  obtain ⟨N,_,null,maximal⟩ := maximal_extension μ ok
    (fun s _ good=>measure_iUnion_null (fun i=>good i)) ⟨∅,MeasurableSet.empty⟩ (measure_empty)
  let B : MeasSet X := ⟨N.valᶜ,N.property.compl⟩
  have full : ν.real B.val=ν.real univ := by
    change ν.real N.valᶜ=_;rw [measureReal_compl N.property,(measureReal_eq_zero_iff (measure_ne_top ν _)).2 null,sub_zero]
  have ac : μ.restrict B.val ≪ ν := Measure.AbsolutelyContinuous.mk (fun S ms zs=>by
    have le := maximal ⟨N.val∪S,N.property.union ms⟩ subset_union_left (measure_union_null null zs)
    have diff : μ.real ((N.val∪S)\N.val)=0 := by
      rw [measureReal_diff subset_union_left N.property];exact sub_eq_zero.mpr (le_antisymm le (measureReal_mono subset_union_left))
    rw [Measure.restrict_apply ms]
    have eq : S∩B.val=(N.val∪S)\N.val := by ext x;simp [B]
    exact eq ▸ ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp diff))
  have vanish : ∀ᵐ p ∂((μ.restrict B.val).prod (μ.restrict B.val)),W p=0 := (ac.prod ac).ae_le zero
  rw [Measure.prod_restrict,ae_restrict_iff' (B.property.prod B.property)] at vanish
  have stable : stableSet μ W B.val := ⟨B.property,vanish.mono fun _ h h₁ h₂=>h ⟨h₁,h₂⟩⟩
  have b := independent_le_alpha μ stable
  have same : μ.real B.val=ν.real univ := (b.trans sat).antisymm (full ▸ ENNReal.toReal_mono (measure_ne_top μ _) (dom B.val))
  have sub : ν≤μ.restrict B.val := Measure.le_iff.2 (fun S ms=>by
    rw [Measure.restrict_apply ms]
    have eq : ν (S∩B.val)=ν S := by
      have empty : ν (S\B.val)=0 := measure_mono_null (show S\B.val⊆N.val by intro x h;simpa [B] using h.2) null
      have split := measure_inter_add_diff (μ:=ν) S B.property
      simpa only [empty,add_zero] using split
    rw [←eq];exact dom _)
  have total : ν univ=(μ.restrict B.val) univ := by
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ν.real univ=(μ.restrict B.val).real univ;rw [measureReal_restrict_apply_univ,same]
  have equal : ν=μ.restrict B.val := by
    ext S ms
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ν.real S=(μ.restrict B.val).real S
    have snd := ENNReal.toReal_mono (measure_ne_top _ _) (sub Sᶜ)
    change ν.real Sᶜ≤(μ.restrict B.val).real Sᶜ at snd
    rw [measureReal_compl ms,measureReal_compl ms] at snd
    have fixed : ν.real univ=(μ.restrict B.val).real univ := congrArg ENNReal.toReal total
    linarith only [snd,fixed,show ν.real S≤(μ.restrict B.val).real S from ENNReal.toReal_mono (measure_ne_top _ _) (sub S)]
  exact ⟨B,stable,b.antisymm (same ▸ sat),equal⟩
end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.saturated_carrier
