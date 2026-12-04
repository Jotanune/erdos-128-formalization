import Rigidity_WindowPresentation

open MeasureTheory Set Filter Topology
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X : Type} [MeasurableSpace X]

def eraseSquare (S : Set X) (K : X × X → ℝ) := (S ×ˢ S)ᶜ.indicator K

/-- Deleting all internal edges of a marked independent set from a cut
approximant costs at most one more copy of the cut error. This gives
independence-preserving finite approximants without a marked sampling theorem. -/
theorem erase_independent_square (μ : Measure X) [IsFiniteMeasure μ] {W K : X × X → ℝ}
    (wm : Measurable W) (kw : ∀ p,W p ∈ Icc 0 1) (km : Measurable K) (kb : ∀ p,K p ∈ Icc 0 1)
    {S : Set X} (ind : stableSet μ W S) {δ : ℝ} (cut : rectBound μ (fun p => W p-K p) δ) :
    rectBound μ (fun p => W p-eraseSquare S K p) (2*δ) := by
  classical
  let B := S ×ˢ S
  let ν := μ.prod μ
  have b : MeasurableSet B := ind.1.prod ind.1
  have ik : Integrable K ν := bounded_integrable ν km kb
  have iw : Integrable W ν := bounded_integrable ν wm kw
  have zero := rectangle_independent μ ind
  change (∫ p in B,W p ∂ν)=0 at zero
  have budget := cut S S ind.1 ind.1
  change |∫ p in B,W p-K p ∂ν|≤δ at budget
  rw [integral_sub iw.integrableOn ik.integrableOn,zero,zero_sub,abs_neg] at budget
  have full : (∫ p,B.indicator K p ∂ν)≤δ := by
    rw [integral_indicator b]
    exact (le_abs_self _).trans budget
  intro T R ht hr
  let C := T ×ˢ R
  have identity : (fun p => W p-eraseSquare S K p) = (fun p => (W p-K p)+B.indicator K p) := by
    funext p
    by_cases h : p ∈ B <;> simp [eraseSquare,B,Set.indicator,h,show p ∈ S ×ˢ S ↔ p ∈ B from Iff.rfl]
  have nn (p) : 0 ≤ B.indicator K p := Set.indicator_nonneg (fun t _ => (kb t).1) _
  have bound : (∫ p in C,B.indicator K p ∂ν) ≤ δ := by
    exact (setIntegral_le_integral (ik.indicator b) (Eventually.of_forall nn)).trans full
  have pos : 0≤∫ p in C,B.indicator K p ∂ν := integral_nonneg nn
  rw [identity]
  change |∫ p in C,(W p-K p)+B.indicator K p ∂ν|≤2*δ
  rw [integral_add (f := fun p => W p-K p) (g := B.indicator K) (μ := ν.restrict C) (iw.sub ik).integrableOn (ik.indicator b).integrableOn]
  have first := cut T R ht hr
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ δ+δ := add_le_add first (by rw [abs_of_nonneg pos];exact bound)
    _ = _ := by ring

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.erase_independent_square

