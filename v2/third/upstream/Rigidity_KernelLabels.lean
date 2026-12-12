import Rigidity_KernelOrientation
import Rigidity_KernelMatching

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J T : Type}

def outsideLabel : J ⊕ J → ShoreLabel J := Sum.elim smallLabel largeLabel

def partitionLabel (A : Set X) (r : X → T) (P : Set T) (e : J ⊕ J ≃ P) (x : X) : ShoreLabel J := by
  classical
  exact if x ∈ A then coreLabel else if h : r x ∈ P then outsideLabel (e.symm ⟨r x,h⟩) else restLabel

theorem outside_injective : Function.Injective (outsideLabel (J := J)) := by
  rintro (a|a) (b|b) h <;> simp_all [outsideLabel,smallLabel,largeLabel]

theorem partition_sides (A : Set X) (r : X → T) (P : Set T) (e : J ⊕ J ≃ P)
    (j : J ⊕ J) :
    {x | partitionLabel A r P e x = outsideLabel j} = Aᶜ ∩ {x | r x = (e j).val} := by
  classical
  ext x
  by_cases a : x ∈ A
  · cases j <;> simp [partitionLabel,a,coreLabel,outsideLabel,smallLabel,largeLabel]
  · by_cases h : r x ∈ P
    · simp only [mem_setOf_eq,partitionLabel,if_neg a,dif_pos h,mem_inter_iff,mem_compl_iff,a,not_false_eq_true,true_and,
        if_false,outside_injective.eq_iff]
      exact e.symm_apply_eq.trans Subtype.ext_iff
    · have diff : r x ≠ (e j).val := fun eq => h (eq ▸ (e j).property)
      cases j <;> simp [partitionLabel,a,h,diff,outsideLabel,restLabel,smallLabel,largeLabel]

theorem partition_core (A : Set X) (r : X → T) (P : Set T) (e : J ⊕ J ≃ P) :
    {x | partitionLabel A r P e x = coreLabel} = A ∧
    {x | partitionLabel A r P e x = restLabel} = Aᶜ ∩ {x | r x ∉ P} := by
  classical
  have cmp (i : J ⊕ J) : outsideLabel i ≠ coreLabel ∧ outsideLabel i ≠ restLabel := by
    cases i <;> simp [outsideLabel,smallLabel,largeLabel,coreLabel,restLabel]
  have different : (coreLabel : ShoreLabel J) ≠ restLabel := by simp [coreLabel,restLabel]
  constructor <;> ext x <;> by_cases a : x ∈ A <;> by_cases h : r x ∈ P <;>
    simp [partitionLabel,a,h,different,Ne.symm different,(cmp _).1,(cmp _).2]

theorem measurable_partition [MeasurableSpace X] (A : Set X) (hA : MeasurableSet A)
    (r : X → T) (hr : ∀ t, MeasurableSet {x | r x=t}) (P : Set T) (pmeas : MeasurableSet (r ⁻¹' P))
    (e : J ⊕ J ≃ P) : ∀ i, MeasurableSet (block (partitionLabel A r P e) i) := by
  rintro ((b|j)|j)
  · cases b
    · change MeasurableSet {x | partitionLabel A r P e x = coreLabel}
      rw [(partition_core A r P e).1];exact hA
    · change MeasurableSet {x | partitionLabel A r P e x = restLabel}
      rw [(partition_core A r P e).2];exact hA.compl.inter pmeas.compl
  · change MeasurableSet {x | partitionLabel A r P e x = outsideLabel (.inl j)}
    rw [partition_sides];exact hA.compl.inter (hr _)
  · change MeasurableSet {x | partitionLabel A r P e x = outsideLabel (.inr j)}
    rw [partition_sides];exact hA.compl.inter (hr _)

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.outside_injective
#print axioms SparseHalfSuite.Graphon.partition_sides
#print axioms SparseHalfSuite.Graphon.partition_core
#print axioms SparseHalfSuite.Graphon.measurable_partition

