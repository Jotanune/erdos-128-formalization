import Rigidity_WindowMarkedCells

open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section

/-- The approximation input from graphon sampling. It asks only for finite
triangle-free kernels arbitrarily close in cut distance. The alignment is
recorded by the measurable vertex map on the interval. -/
def FiniteCutApproximation : Prop := ∀ W, AdmissibleKernel W → ∀ ε : ℝ, 0<ε →
    ∃ (g : WindowGraph) (p : ℝ → g.Sites), Measurable p ∧
      rectBound levelMeasure (fun t => W t-g.step p t) ε

theorem graphon_completion_interior (sample : FiniteCutApproximation) (published : DiscreteCompletion)
    {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W) (S : MeasSet ℝ) (ind : stableSet levelMeasure W S.val)
    (lo : 3/8 < levelMeasure.real S.val) (hi : levelMeasure.real S.val < 1/2) :
    kernelBeta levelMeasure W ≤ levelMeasure.real S.val*(1/2-levelMeasure.real S.val)/2 := by
  by_contra! less
  let gap := kernelBeta levelMeasure W-levelMeasure.real S.val*(1/2-levelMeasure.real S.val)/2
  obtain ⟨g,p,mp,cut⟩ := sample W hW (gap/2) (by dsimp [gap];linarith)
  have bound := completion_from_approximation hW S ind lo hi.le published g p mp cut
  dsimp [gap] at bound
  linarith

/-- At independence at least two fifths, a limiting counterexample must attain
both sharp values. Trimming to nine twentieths avoids any boundary assumption at one half. -/
theorem limiting_equality (sample : FiniteCutApproximation) (published : DiscreteCompletion)
    {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W)
    (high : 2/5≤kernelAlpha levelMeasure W) (bad : 1/50≤kernelBeta levelMeasure W) :
    kernelAlpha levelMeasure W = 2/5 ∧ kernelBeta levelMeasure W = 1/50 := by
  obtain ⟨A,ind,mass⟩ := independence_attained levelMeasure hW.meas
  let t := min (kernelAlpha levelMeasure W) (9/20)
  have low : 2/5≤t := le_min high (by norm_num)
  have highT : t ≤ 9/20 := min_le_right _ _
  obtain ⟨D,sub,m⟩ := unit_interval_submass A t
    ⟨by linarith,by rw [mass];exact min_le_left _ _⟩
  have upper := graphon_completion_interior sample published hW D (stable_subset _ ind D.property sub)
    (by rw [m];linarith) (by rw [m];linarith)
  rw [m] at upper
  have product := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr low)
  have eq : t = 2/5 := by nlinarith
  have strict : t < 9/20 := by rw [eq];norm_num
  have original : kernelAlpha levelMeasure W = t := by
    by_contra no
    have := min_eq_right (le_of_not_ge (show ¬ kernelAlpha levelMeasure W ≤ 9/20 by
      intro h; exact no (min_eq_left h).symm))
    exact strict.ne this
  exact ⟨original.trans eq,le_antisymm (by rw [eq] at upper;linarith) bad⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.graphon_completion_interior
#print axioms SparseHalfSuite.Graphon.limiting_equality

