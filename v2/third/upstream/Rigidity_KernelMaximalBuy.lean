import Rigidity_KernelCutBills
import Rigidity_KernelHighRegion

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Successive near-suprema among extensions produce a maximal admissible mass
above a given seed. No topology on the space of kernels is needed. -/
theorem maximal_extension (μ : Measure X) [IsProbabilityMeasure μ] (ok : MeasSet X → Prop)
    (closed : ∀ s : ℕ → MeasSet X, Monotone (fun n => (s n).val) → (∀ n,ok (s n)) →
      ok ⟨⋃ n,(s n).val,MeasurableSet.iUnion (fun n => (s n).property)⟩)
    (A : MeasSet X) (start : ok A) :
    ∃ B : MeasSet X, A.val ⊆ B.val ∧ ok B ∧ ∀ T : MeasSet X,B.val ⊆ T.val → ok T → μ.real T.val ≤ μ.real B.val := by
  let G := {S : MeasSet X // ok S}
  let eps (n : ℕ) := 1/((n:ℝ)+1)
  have extend (s : G) (n : ℕ) : ∃ t : G,s.val.val ⊆ t.val.val ∧
      ∀ v : G,s.val.val ⊆ v.val.val → μ.real v.val.val ≤ μ.real t.val.val+eps n := by
    let V := (fun t : G => μ.real t.val.val) '' {v | s.val.val ⊆ v.val.val}
    have ne : V.Nonempty := ⟨_,s,Subset.rfl,rfl⟩
    have bd : BddAbove V := by
      refine ⟨1,?_⟩
      rintro _ ⟨v,_,rfl⟩;simpa using measureReal_mono (μ := μ) (subset_univ v.val.val)
    have pos : 0 < eps n := by dsimp [eps];positivity
    obtain ⟨_,⟨t,st,rfl⟩,high⟩ := exists_lt_of_lt_csSup ne (show sSup V-eps n<sSup V by linarith)
    refine ⟨t,st,fun v sv => ?_⟩
    have upper := le_csSup bd (show μ.real v.val.val ∈ V from ⟨v,sv,rfl⟩)
    linarith
  choose next step best using extend
  let s : ℕ → G := Nat.rec (⟨A,start⟩ : G) (fun n v => next v n)
  have mono : Monotone (fun n => (s n).val.val) := monotone_nat_of_le_succ (fun n => step (s n) n)
  let B : MeasSet X := ⟨⋃ n,(s n).val.val,MeasurableSet.iUnion fun n => (s n).val.property⟩
  have sub (n) : (s n).val.val ⊆ B.val := subset_iUnion (fun j => (s j).val.val) n
  refine ⟨B,sub 0,closed (fun n => (s n).val) mono (fun n => (s n).property),?_⟩
  intro T bt good
  have bound (n : ℕ) : μ.real T.val ≤ μ.real B.val+eps n := by
    have le := best (s n) n ⟨T,good⟩ ((sub n).trans bt)
    exact le.trans (add_le_add_right (measureReal_mono (μ := μ) (sub (n+1))) _)
  have limit : Tendsto (fun n => μ.real B.val+eps n) atTop (𝓝 (μ.real B.val)) := by
    simpa [eps] using (tendsto_const_nhds (x := μ.real B.val)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit (Eventually.of_forall bound)

def cheapRegion (μ : Measure X) (W : X × X → ℝ) (s : MeasSet X) :=
  μ.real s.val ≤ 1/2 ∧ rectangleBill μ W s.val s.val/2 ≤ (μ.real s.val-2/5)/10

theorem cheap_limit (μ : Measure X) [IsFiniteMeasure μ] {W : X × X → ℝ}
    (hm : Measurable W) (hw : ∀ p,W p ∈ Icc 0 1) (s : ℕ → MeasSet X)
    (mono : Monotone (fun n => (s n).val)) (ok : ∀ n,cheapRegion μ W (s n)) :
    cheapRegion μ W ⟨⋃ n,(s n).val,MeasurableSet.iUnion (fun n => (s n).property)⟩ := by
  let U := ⋃ n,(s n).val
  have M : Tendsto (fun n => μ.real (s n).val) atTop (𝓝 (μ.real U)) := by
    have lim := tendsto_setIntegral_of_monotone (μ := μ) (fun n => (s n).property) mono
      (integrable_const (μ := μ) (1:ℝ)).integrableOn
    simpa [setIntegral_const,U] using lim
  let box := fun n => (s n).val ×ˢ (s n).val
  have bm : Monotone box := fun _ _ h => Set.prod_mono (mono h) (mono h)
  have rect : (⋃ n,box n) = U ×ˢ U := by
    ext p
    constructor
    · intro h
      obtain ⟨n,h⟩ := mem_iUnion.mp h
      exact ⟨mem_iUnion.mpr ⟨n,h.1⟩,mem_iUnion.mpr ⟨n,h.2⟩⟩
    · rintro ⟨a,b⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp a
      obtain ⟨j,hj⟩ := mem_iUnion.mp b
      exact mem_iUnion.mpr ⟨max i j,mono (le_max_left _ _) hi,mono (le_max_right _ _) hj⟩
  have R := tendsto_setIntegral_of_monotone (fun n => (s n).property.prod (s n).property) bm
    (bounded_integrable (μ.prod μ) hm hw).integrableOn
  rw [rect] at R
  exact ⟨le_of_tendsto_of_tendsto M tendsto_const_nhds (Eventually.of_forall fun n => (ok n).1),
    le_of_tendsto_of_tendsto (R.div_const 2) ((M.sub_const (2/5)).div_const 10) (Eventually.of_forall fun n => (ok n).2)⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.maximal_extension
#print axioms SparseHalfSuite.Graphon.cheap_limit

