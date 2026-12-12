import Rigidity_WindowLocal
import Rigidity_WindowCompletion

open MeasureTheory Set Filter Topology Finset R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction FiniteCheck
noncomputable section

/-- Cut compactness on the triangle-free locus, stated using aligned finite
partitions of the interval. This is the compactness input from graph limit theory. -/
def AlignedCompactness : Prop := ∀ (g : ℕ → WindowGraph) (w : ∀ n,V (g n).Sites), (∀ n, capacities (w n)) →
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (W : ℝ × ℝ → ℝ), AdmissibleKernel W ∧
    ∃ (p : ∀ n,Presentation (g (φ n)) (w (φ n))) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
    ∀ n,rectBound levelMeasure (fun t => W t-(g (φ n)).step (p n).label t) (δ n)

theorem step_independent {g : WindowGraph} {w : V g.Sites} (P : Presentation g w)
    {s : Finset g.Sites} (ind : Independent g.rel s) :
    value w s ≤ kernelAlpha levelMeasure (g.step P.label) := by
  obtain ⟨S,hS,eq⟩ := lift_independent levelMeasure P.label (fun i => P.meas (measurableSet_singleton i))
    (W := g.step P.label) (A := matrixOf g.rel) (Filter.EventuallyEq.rfl) s
    (fun i hi j hj => by simp [matrixOf,ind i hi j hj])
  have le := independent_le_alpha levelMeasure hS
  rwa [eq,P.masses] at le

/-- Qualitative independence window for all finite weighted triangle-free graphs.
The inputs concern finite edit neighbourhoods, discrete completion, ordinary cut
compactness and cut approximation by finite triangle-free graphons. -/
theorem weighted_independence_window (compactness : AlignedCompactness) (sample : FiniteCutApproximation)
    (razborov : DiscreteCompletion) (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (petersen : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Petersen.adjacent) η) :
    ∃ ε : ℝ,0<ε ∧ ∀ (g : WindowGraph) (w : V g.Sites), capacities w →
      ∀ S : Finset g.Sites, Independent g.rel S → 2/5-ε ≤ value w S → beta (matrixOf g.rel) w ≤ 1/50 := by
  by_contra! no
  have witnesses (n : ℕ) := no (1/((n:ℝ)+1)) (by positivity)
  choose g w cap S ind high bad using witnesses
  obtain ⟨φ,inc,W,hW,P,δ,lim,cut⟩ := compactness g w cap
  let G n := g (φ n)
  let v n := w (φ n)
  have near : Tendsto (fun n => (2/5:ℝ)-1/((φ n:ℝ)+1)) atTop (𝓝 (2/5)) := by
    simpa using (tendsto_const_nhds (x := (2/5:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop)
  have many := alpha_cut_upper levelMeasure hW.meas hW.range (fun n => (G n).step (P n).label)
    (fun n => (G n).step_meas (P n).meas) lim cut near (fun n => (high (φ n)).trans (step_independent (P n) (ind _)))
  have costly : 1/50 ≤ kernelBeta levelMeasure W := le_of_tendsto_of_tendsto tendsto_const_nhds
    (finite_beta_cut hW G v P cut lim) (Eventually.of_forall fun n => (bad (φ n)).le)
  have equality := limiting_equality sample razborov hW many costly
  rcases (unit_interval_equality hW.meas hW.range hW.sym hW.triangle).mp equality with C|Peters
  · obtain ⟨n,h⟩ := (local_model_stability _ pentagon C G v P lim cut).exists
    exact (bad (φ n)).not_ge h
  · obtain ⟨n,h⟩ := (local_model_stability _ petersen Peters G v P lim cut).exists
    exact (bad (φ n)).not_ge h

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.step_independent
#print axioms SparseHalfSuite.Graphon.weighted_independence_window

