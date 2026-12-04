import Rigidity_KernelLabels

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J T : Type} [MeasurableSpace X] [DecidableEq J] [Countable J]

omit [Countable J] [MeasurableSpace X] in theorem trace_match (A : Set X) (r : X → T) (P : Set T) (e : J ⊕ J ≃ P) (F : T → T)
    (inv : Function.Involutive F) (pair : ∀ j, (e (.inr j)).val = F (e (.inl j)).val)
    {x y : X} (hx : x ∉ A) (hy : y ∉ A) (present : r x ∈ P) (partner : r y = F (r x)) :
    matchingBill (partitionLabel A r P e x) (partitionLabel A r P e y) = 1 := by
  let k := e.symm ⟨r x,present⟩
  have src : r x = (e k).val := congrArg Subtype.val (e.apply_symm_apply ⟨r x,present⟩).symm
  have atX : partitionLabel A r P e x = outsideLabel k := by
    have mem : x ∈ Aᶜ ∩ {v | r v = (e k).val} := ⟨hx,src⟩
    rwa [← partition_sides] at mem
  rw [atX]
  rcases ek : k with j|j
  · have dest : r y = (e (.inr j)).val := by rw [partner,src,ek,← pair]
    have mem : y ∈ Aᶜ ∩ {v | r v = (e (.inr j)).val} := ⟨hy,dest⟩
    rw [← partition_sides] at mem
    rw [show partitionLabel A r P e y = outsideLabel (.inr j) from mem]
    simp [outsideLabel,smallLabel,largeLabel,matchingBill]
  · have dest : r y = (e (.inl j)).val := by rw [partner,src,ek,pair,inv]
    have mem : y ∈ Aᶜ ∩ {v | r v = (e (.inl j)).val} := ⟨hy,dest⟩
    rw [← partition_sides] at mem
    rw [show partitionLabel A r P e y = outsideLabel (.inl j) from mem]
    simp [outsideLabel,smallLabel,largeLabel,matchingBill]

theorem partition_dominates (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p, W p ∈ Icc 0 1) (A : Set X) (hA : MeasurableSet A)
    (r : X → T) (hr : ∀ t, MeasurableSet {x | r x=t}) (P : Set T) (pmeas : MeasurableSet (r ⁻¹' P))
    (e : J ⊕ J ≃ P) (F : T → T) (inv : Function.Involutive F)
    (pair : ∀ j, (e (.inr j)).val = F (e (.inl j)).val)
    (extEdges : ∀ᵐ x ∂(μ.restrict Aᶜ), ∀ᵐ y ∂(μ.restrict Aᶜ),
      0 < W (x,y) → r x ∈ P ∧ r y = F (r x)) :
    W ≤ᵐ[μ.prod μ] fun p => matchingBill (partitionLabel A r P e p.1) (partitionLabel A r P e p.2) := by
  let c := partitionLabel A r P e
  have mc := measurable_partition A hA r hr P pmeas e
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm (countable_model_measurable c mc matchingBill))).mpr
  filter_upwards [(ae_restrict_iff' hA.compl).mp extEdges] with x hx
  by_cases xa : x ∈ A
  · have tag : c x = coreLabel := by simp [c,partitionLabel,xa]
    have all (q : ShoreLabel J) : matchingBill coreLabel q = 1 := by
      rcases q with (a|i)|i
      · cases a <;> rfl
      all_goals rfl
    exact Eventually.of_forall fun y => by change W (x,y) ≤ matchingBill (c x) (c y);rw [tag,all]; exact (hw _).2
  filter_upwards [(ae_restrict_iff' hA.compl).mp (hx xa)] with y hy
  by_cases ya : y ∈ A
  · have tag : c y = coreLabel := by simp [c,partitionLabel,ya]
    change W (x,y) ≤ matchingBill (c x) (c y)
    rw [tag]
    have all (q : ShoreLabel J) : matchingBill q coreLabel = 1 := by
      rcases q with (a|i)|i
      · cases a <;> rfl
      all_goals rfl
    rw [all];exact (hw _).2
  by_cases pos : 0 < W (x,y)
  · obtain ⟨present,partner⟩ := hy ya pos
    change W (x,y) ≤ matchingBill (c x) (c y)
    rw [show matchingBill (c x) (c y) = 1 from trace_match A r P e F inv pair xa ya present partner]
    exact (hw _).2
  · exact (le_of_not_gt pos).trans (matching_range _ _).1

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.trace_match
#print axioms SparseHalfSuite.Graphon.partition_dominates

