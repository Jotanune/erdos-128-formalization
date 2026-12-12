import Rigidity_KernelMaximalBuy

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- Every ultralimit of measures dominated by a fixed finite measure is a
countably additive measure. The domination controls the tails of disjoint unions. -/
theorem dominated_setwise_limit (μ : Measure X) [IsFiniteMeasure μ]
    (m : ℕ → Measure X) (dom : ∀ n,m n ≤ μ) (U : Ultrafilter ℕ) :
    ∃ ν : Measure X, ν ≤ μ ∧ ∀ S, MeasurableSet S →
      Tendsto (fun n => (m n).real S) U (𝓝 (ν.real S)) := by
  classical
  letI (n : ℕ) : IsFiniteMeasure (m n) := ⟨lt_of_le_of_lt (dom n univ) (measure_lt_top μ univ)⟩
  have limits (S : Set X) : ∃ v ∈ Icc 0 (μ.real S),
      Tendsto (fun n => (m n).real S) U (𝓝 v) := by
    apply isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => (m n).real S))
    change ∀ᶠ n in (U : Filter ℕ), (m n).real S ∈ Icc 0 (μ.real S)
    exact Filter.Eventually.of_forall fun n => ⟨measureReal_nonneg, ENNReal.toReal_mono (measure_ne_top μ S) (dom n S)⟩
  choose c bounds lim using limits
  have empty : c ∅ = 0 := by
    apply le_antisymm _ (bounds ∅).1
    simpa using (bounds ∅).2
  have series {s : ℕ → Set X} (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
      HasSum (fun i => c (s i)) (c (⋃ i,s i)) := by
    let A := ⋃ i,s i
    have H : HasSum (fun i => μ.real (s i)) (μ.real A) := by
      simpa [A,setIntegral_const] using hasSum_integral_iUnion hm hd (integrable_const (μ := μ) (1:ℝ)).integrableOn
    have estimates (T : Finset ℕ) :
        c A - μ.real A + ∑ i ∈ T, μ.real (s i) ≤ ∑ i ∈ T,c (s i) ∧ ∑ i ∈ T,c (s i) ≤ c A := by
      let D := ⋃ i ∈ T,s i
      have dm : MeasurableSet D := MeasurableSet.biUnion T.countable_toSet (fun i _ => hm i)
      have sub : D ⊆ A := by
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i,(mem_iUnion.mp hi).choose_spec⟩
      have dis : PairwiseDisjoint (T : Set ℕ) s := fun i _ j _ ij => hd ij
      have finite (ν : Measure X) [IsFiniteMeasure ν] : ν.real D=∑ i ∈ T, ν.real (s i) :=
        measureReal_biUnion_finset dis (fun i _ => hm i)
      have add : c D = ∑ i ∈ T,c (s i) := by
        apply tendsto_nhds_unique (lim D)
        simpa only [finite] using tendsto_finset_sum T (fun i _ => lim (s i))
      have tail : c (A \ D) = c A-c D := by
        apply tendsto_nhds_unique (lim _)
        have eq (n) := measureReal_diff (μ := m n) sub dm (measure_ne_top (m n) A)
        simpa only [eq] using (lim A).sub (lim D)
      have bound := bounds (A \ D)
      rw [tail,measureReal_diff sub dm,finite,add] at bound
      constructor <;> linarith [bound.1,bound.2]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (fun T => (estimates T).1) (fun T => (estimates T).2)
    simpa using (tendsto_const_nhds (x := c A-μ.real A)).add H
  let ν := Measure.ofMeasurable (fun S _ => ENNReal.ofReal (c S)) (by simp [empty]) (by
    intro s hm hd
    have h := series hm hd
    change ENNReal.ofReal (c (⋃ i,s i)) = ∑' i, ENNReal.ofReal (c (s i))
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => (bounds (s i)).1) h.summable])
  have val (S : Set X) (hm : MeasurableSet S) : ν S=ENNReal.ofReal (c S) := Measure.ofMeasurable_apply S hm
  refine ⟨ν,Measure.le_iff.2 (fun S hm => ?_),fun S hm => ?_⟩
  · rw [val S hm,← ofReal_measureReal (μ := μ) (s := S)]
    exact ENNReal.ofReal_le_ofReal (bounds S).2
  · simpa only [measureReal_def,val S hm,ENNReal.toReal_ofReal (bounds S).1] using lim S

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.dominated_setwise_limit

