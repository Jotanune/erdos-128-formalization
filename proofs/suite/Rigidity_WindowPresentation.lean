import Rigidity_GraphonEquality
import Rigidity_KernelCutAlpha
import Main_RealCompletion

open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction
noncomputable section

/-- Finite graphs are numbered starting at zero. Probability weights may vanish. -/
structure WindowGraph where
  predOrder : ℕ
  adj : Fin (predOrder+1) → Fin (predOrder+1) → Bool
  sym : Symmetric (fun i j => adj i j = true)
  loopless : Irreflexive (fun i j => adj i j = true)
  tri : TriangleFree (fun i j => adj i j = true)

abbrev WindowGraph.Sites (g : WindowGraph) := Fin (g.predOrder+1)
abbrev WindowGraph.rel (g : WindowGraph) (i j : g.Sites) := g.adj i j=true
def WindowGraph.step (g : WindowGraph) (p : ℝ → g.Sites) (x : ℝ × ℝ) :=
  matrixOf g.rel (p x.1) (p x.2)
theorem WindowGraph.step_meas (g : WindowGraph) {p : ℝ → g.Sites} (h : Measurable p) :
    Measurable (g.step p) :=
  (measurable_of_countable (fun z : g.Sites × g.Sites => matrixOf g.rel z.1 z.2)).comp
    ((h.comp measurable_fst).prodMk (h.comp measurable_snd))
theorem WindowGraph.step_range (g : WindowGraph) (p : ℝ → g.Sites) (x) : g.step p x ∈ Set.Icc 0 1 := by
  unfold WindowGraph.step matrixOf
  split <;> constructor <;> norm_num

/-- A representative on the same Lebesgue space as the limit. The map can change
with the index and is allowed to split each vertex into measurable pieces. -/
structure Presentation (g : WindowGraph) (w : V g.Sites) where
  label : ℝ → g.Sites
  meas : Measurable label
  masses : partMass levelMeasure label = w

structure AdmissibleKernel (W : ℝ × ℝ → ℝ) : Prop where
  meas : Measurable W
  range : ∀ p,W p ∈ Set.Icc 0 1
  sym : ∀ᵐ p ∂(levelMeasure.prod levelMeasure), W p=W p.swap
  triangle : ∫ p,triangleTerm W p ∂((levelMeasure.prod levelMeasure).prod levelMeasure)=0

theorem finite_beta_cut {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W) (g : ℕ → WindowGraph)
    (w : ∀ n,V (g n).Sites) (p : ∀ n,Presentation (g n) (w n)) {δ : ℕ → ℝ}
    (cut : ∀ n,rectBound levelMeasure (fun t => W t-(g n).step (p n).label t) (δ n))
    (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => beta (matrixOf (g n).rel) (w n)) atTop (𝓝 (kernelBeta levelMeasure W)) := by
  have bound (n) : |kernelBeta levelMeasure W-beta (matrixOf (g n).rel) (w n)|≤δ n/2 := by
    have hc := beta_cut_bound levelMeasure ((g n).step_meas (p n).meas) hW.meas
      ((g n).step_range _) hW.range (cut n)
    unfold WindowGraph.step at hc
    rwa [complete_kernel levelMeasure (p n).label (p n).meas (matrixOf (g n).rel) (Filter.EventuallyEq.rfl),
      (p n).masses] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => kernelBeta levelMeasure W-δ n/2) (h := fun n => kernelBeta levelMeasure W+δ n/2)
  · simpa using (tendsto_const_nhds (x := kernelBeta levelMeasure W)).sub (lim.div_const 2)
  · simpa using (tendsto_const_nhds (x := kernelBeta levelMeasure W)).add (lim.div_const 2)
  · intro n;linarith [(abs_le.mp (bound n)).2]
  · intro n;linarith [(abs_le.mp (bound n)).1]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.WindowGraph.step_meas
#print axioms SparseHalfSuite.Graphon.WindowGraph.step_range
#print axioms SparseHalfSuite.Graphon.finite_beta_cut

