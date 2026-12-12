import Rigidity_PatternPartition
open MeasureTheory Set Finset Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X J : Type} [MeasurableSpace X] [Fintype J] [DecidableEq J]

theorem measurable_pattern_event (B : J→Set X) (bm : ∀ j,MeasurableSet (B j))
    (p : Finset J→Prop) : MeasurableSet {x | p (membershipPattern B x)} := by
  classical
  have eq : {x | p (membershipPattern B x)}=⋃ P : {P : Finset J // p P}, patternFibre B P.val := by
    ext x;constructor
    · intro h;exact mem_iUnion.mpr ⟨⟨membershipPattern B x,h⟩,rfl⟩
    · intro h;obtain ⟨P,hP⟩:=mem_iUnion.mp h
      change membershipPattern B x=P.val at hP
      change p (membershipPattern B x);rw [hP];exact P.property
  rw [eq];exact MeasurableSet.iUnion (fun P=>measurable_patternFibre bm _)

theorem intersecting_patterns_stable (μ : Measure X) {W : X×X→ℝ} (wb : ∀ p,0≤W p)
    (B : J→Set X) (stable : ∀ j,stableSet μ W (B j)) {m : ℕ}
    (cover : ∀ᵐ x ∂μ,multiplicity B x=(m:ℝ)) (p : Finset J→Prop)
    (intersect : ∀ A C,p A → p C → ¬Disjoint A C) :
    stableSet μ W {x | p (membershipPattern B x)} := by
  obtain ⟨_,_,off⟩:=finite_pattern_cover μ B stable m cover
  refine ⟨measurable_pattern_event B (fun j=>(stable j).1) p,?_⟩
  filter_upwards [off] with z dis
  intro l r;exact le_antisymm (le_of_not_gt (fun edge=>intersect _ _ l r (dis edge))) (wb _)

theorem pattern_count_integral (μ : Measure X) [IsFiniteMeasure μ] (B : J→Set X)
    (bm : ∀ j,MeasurableSet (B j)) (P : Finset J) :
    (∫ x,((membershipPattern B x ∩ P).card:ℝ) ∂μ)=∑ j∈P,μ.real (B j) := by
  classical
  have counts (x : X) : ((membershipPattern B x ∩ P).card:ℝ)=
      ∑ j∈P,(B j).indicator (fun _=>(1:ℝ)) x := by
    have eq : membershipPattern B x ∩ P=P.filter (fun j=>x∈B j) := by
      ext j;simp [mem_membershipPattern,and_comm]
    rw [eq,card_filter];push_cast
    apply Finset.sum_congr rfl;intro j _;by_cases h : x∈B j <;> simp [h]
  simp_rw [counts];rw [integral_finset_sum _ (fun j _=>(integrable_const (1:ℝ)).indicator (bm j))]
  simp [integral_indicator_const, bm]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.measurable_pattern_event
#print axioms SparseHalfSuite.Graphon.intersecting_patterns_stable
#print axioms SparseHalfSuite.Graphon.pattern_count_integral
