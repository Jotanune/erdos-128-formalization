import ThirdDeficit
import Rigidity_KernelFiniteMoments
import Rigidity_GraphonSameWindow

open MeasureTheory Set Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon.Third
open FiniteCheck
noncomputable section

theorem petersen_rows (i : Fin 10) :
    row (realMatrix Petersen.adjacent) (Regular.uniform (Fin 10)) i = 3/10 := by
  have count : ∀ a, (∑ j, if Petersen.adjacent a j then (1:ℕ) else 0) = 3 := by decide
  have norm : (∑ j, realMatrix Petersen.adjacent i j) = 3 := by
    unfold realMatrix
    exact_mod_cast count i
  simp only [row,Regular.uniform,Fintype.card_fin,←Finset.sum_mul,norm]
  norm_num [Regular.orderR]

theorem petersen_degree {W : ℝ × ℝ → ℝ} (model : balancedModel levelMeasure W Petersen.adjacent) :
    ∀ᵐ x ∂levelMeasure, degree levelMeasure W x = 3/10 := by
  obtain ⟨c,mc,masses,eq⟩ := model
  have rows := (finite_model_moments levelMeasure c (fun i => mc (measurableSet_singleton i))
    (realMatrix Petersen.adjacent) eq).1
  rw [masses] at rows
  exact rows.mono fun _ hx => hx.trans (petersen_rows _)

/-- At the endpoint the large-independence branch is rigid. Sampling
remains explicit. The finite completion theorem is proved in the import. -/
theorem high_independence (sample : FiniteCutApproximation)
    {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W)
    (floor : ∀ᵐ x ∂levelMeasure,1/3 ≤ degree levelMeasure W x)
    (high : 2/5 ≤ kernelAlpha levelMeasure W) (bad : 1/50 ≤ kernelBeta levelMeasure W) :
    balancedModel levelMeasure W Pentagon.adjacent := by
  have eq := limiting_equality sample Completion.discrete_completion_proved hW high bad
  rcases (unit_interval_equality hW.meas hW.range hW.sym hW.triangle).mp eq with c | p
  · exact c
  obtain ⟨x,lo,d⟩ := (floor.and (petersen_degree p)).exists
  linarith

theorem large_independence_bound (sample : FiniteCutApproximation)
    {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W)
    (floor : ∀ᵐ x ∂levelMeasure,1/3 ≤ degree levelMeasure W x)
    (high : 2/5 ≤ kernelAlpha levelMeasure W) :
    kernelBeta levelMeasure W ≤ 1/50 ∧
    (kernelBeta levelMeasure W = 1/50 ↔ balancedModel levelMeasure W Pentagon.adjacent) := by
  have back (c : balancedModel levelMeasure W Pentagon.adjacent) :
      kernelBeta levelMeasure W = 1/50 :=
    ((unit_interval_equality hW.meas hW.range hW.sym hW.triangle).mpr (Or.inl c)).2
  refine ⟨?_,fun h => high_independence sample hW floor high h.ge,back⟩
  rcases le_or_gt (kernelBeta levelMeasure W) (1/50) with good|bad
  · exact good
  exact (back (high_independence sample hW floor high bad.le)).le
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.petersen_rows
#print axioms SparseHalfSuite.Graphon.Third.petersen_degree
#print axioms SparseHalfSuite.Graphon.Third.high_independence
#print axioms SparseHalfSuite.Graphon.Third.large_independence_bound
