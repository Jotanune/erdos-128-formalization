import Rigidity_SetwiseLimit

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

/-- The same ultrafilter determines both the one-coordinate marginal and its square.
Equality on rectangles identifies the product, even for an arbitrary measurable test. -/
theorem restriction_square_limit (μ : Measure X) [IsFiniteMeasure μ]
    (D : ℕ → Set X) (U : Ultrafilter ℕ) :
    ∃ ν : Measure X, ν ≤ μ ∧
      (∀ S, MeasurableSet S → Tendsto (fun n => (μ.restrict (D n)).real S) U (𝓝 (ν.real S))) ∧
      ∀ S, MeasurableSet S → Tendsto (fun n => ((μ.prod μ).restrict (D n ×ˢ D n)).real S) U
          (𝓝 ((ν.prod ν).real S)) := by
  obtain ⟨ν,le,one⟩ := dominated_setwise_limit μ (fun n => μ.restrict (D n))
    (fun _ => Measure.restrict_le_self) U
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (le univ) (measure_lt_top μ univ)⟩
  obtain ⟨σ,le₂,two⟩ := dominated_setwise_limit (μ.prod μ) (fun n => (μ.prod μ).restrict (D n ×ˢ D n))
    (fun _ => Measure.restrict_le_self) U
  letI : IsFiniteMeasure σ := ⟨lt_of_le_of_lt (le₂ univ) (measure_lt_top _ _)⟩
  have square : ν.prod ν=σ := by
    apply Measure.prod_eq
    intro S T hs ht
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (by finiteness)).mp
    rw [ENNReal.toReal_mul]
    apply tendsto_nhds_unique (two _ (hs.prod ht))
    have rect (n : ℕ) : ((μ.prod μ).restrict (D n ×ˢ D n)).real (S ×ˢ T) =
          (μ.restrict (D n)).real S * (μ.restrict (D n)).real T := by
      rw [← Measure.prod_restrict,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
      rfl
    simpa only [rect] using (one S hs).mul (one T ht)
  exact ⟨ν,le,one,square.symm ▸ two⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.restriction_square_limit

