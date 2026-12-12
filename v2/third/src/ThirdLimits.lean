import ThirdEquality
import Rigidity_ThirdCompact

open MeasureTheory Set Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon.Third
open FiniteCheck Minimum
noncomputable section

theorem rectangles_add {W U V : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W) (hU : AdmissibleKernel U)
    (mv : Measurable V) (bv : ∀ p,V p ∈ Icc 0 1)
    {δ ε : ℝ} (cut : rectBound levelMeasure (fun p => W p - U p) δ)
    (near : rectBound levelMeasure (fun p => U p - V p) ε) :
    rectBound levelMeasure (fun p => W p - V p) (δ+ε) := by
  intro S T hs ht
  have one := abs_le.mp (cut S T hs ht)
  have two := abs_le.mp (near S T hs ht)
  rw [integral_sub (bounded_integrable _ hW.meas hW.range)
    (bounded_integrable _ hU.meas hU.range)] at one
  rw [integral_sub (bounded_integrable _ hU.meas hU.range)
    (bounded_integrable _ mv bv)] at two
  rw [integral_sub (bounded_integrable _ hW.meas hW.range)
    (bounded_integrable _ mv bv)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A bad sequence cannot converge to the balanced pentagon. The
approximating finite graphs keep the strict violation even when the
margin of that violation goes to zero. -/
theorem exclude_pentagon (sample : FiniteCutApproximation)
    (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    {W : ℝ × ℝ → ℝ} (hW : AdmissibleKernel W) (U : ℕ → ℝ × ℝ → ℝ)
    (hu : ∀ n,AdmissibleKernel (U n)) (bad : ∀ n, 1/50 < kernelBeta levelMeasure (U n))
    {δ : ℕ → ℝ} (lim : Tendsto δ atTop (𝓝 0))
    (near : ∀ n,rectBound levelMeasure (fun p => W p - U n p) (δ n)) :
    ¬balancedModel levelMeasure W Pentagon.adjacent := by
  intro model
  let ε n := min (kernelBeta levelMeasure (U n) - 1/50) (1/((n:ℝ)+1))
  have ep n : 0 < ε n := lt_min (sub_pos.mpr (bad n)) (by positivity)
  have small : Tendsto ε atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ep n).le)
    (fun n => min_le_right _ _)
  choose g p mp cut using fun n => sample (U n) (hu n) (ε n) (ep n)
  let w n := partMass levelMeasure (p n)
  let pres (n) : Presentation (g n) (w n) := ⟨p n,mp n,rfl⟩
  have combined n := rectangles_add hW (hu n) ((g n).step_meas (mp n))
    ((g n).step_range _) (near n) (cut n)
  have radius : Tendsto (fun n => δ n + ε n) atTop (𝓝 0) := by simpa using lim.add small
  have safe := local_model_stability Pentagon.adjacent pentagon model g w pres radius combined
  obtain ⟨n,hn⟩ := safe.exists
  have b := (abs_le.mp (beta_cut_bound levelMeasure ((g n).step_meas (mp n)) (hu n).meas
    ((g n).step_range _) (hu n).range (cut n))).2
  unfold WindowGraph.step at b
  rw [complete_kernel levelMeasure (p n) (mp n) (matrixOf (g n).rel) (Filter.EventuallyEq.rfl)] at b
  change beta (matrixOf (g n).rel) (partMass levelMeasure (p n)) ≤ 1/50 at hn
  have margin : ε n ≤ kernelBeta levelMeasure (U n) - 1/50 := min_le_left _ _
  linarith only [hn,b,margin,ep n]

/-- Every failure of the small mean-deficit theorem yields a
triangle-free graphon with exact minimum-degree floor, small
independence and no cheap half. The structural exclusion of this
obstruction is a separate argument in the article. -/
theorem deficit_obstruction (compactness : KernelCutCompactness)
    (sample : FiniteCutApproximation)
    (pentagon : ∃ η,0<η ∧ DiscreteEditAt (realMatrix Pentagon.adjacent) η)
    (sequence : ∀ η : ℝ,0<η → ∃ U,AdmissibleKernel U ∧ deficit levelMeasure U ≤ η ∧
      1/50 < kernelBeta levelMeasure U) :
    ∃ W,AdmissibleKernel W ∧ (∀ᵐ x ∂levelMeasure, 1/3 ≤ degree levelMeasure W x) ∧
      kernelAlpha levelMeasure W < 2/5 ∧ 1/50 ≤ kernelBeta levelMeasure W := by
  let η (n : ℕ) := 1/((n:ℝ)+1)
  have ep n : 0<η n := by dsimp [η];positivity
  choose U hu low bad using fun n => sequence (η n) (ep n)
  obtain ⟨φ,increase,W,hw,e,δ,dist,near⟩ := compactness U hu
  let V n := relabelKernel (e n) (U (φ n))
  have hv n : AdmissibleKernel (V n) := relabel_admissible (e n) (near n).1 (hu (φ n))
  have cut n : rectBound levelMeasure (fun p => W p - V n p) (δ n) := (near n).2
  have floors n : deficit levelMeasure W ≤ η (φ n) + δ n := by
    have comp := deficit_compare levelMeasure hw.meas hw.range (hv n).meas (hv n).range (cut n)
    dsimp [V] at comp
    rw [relabel_deficit levelMeasure (e n) (near n).1] at comp
    exact comp.trans (add_le_add_right (low _) _)
  have limit : Tendsto (fun n=>η (φ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp increase.tendsto_atTop
  have upper := le_of_tendsto_of_tendsto' tendsto_const_nhds (limit.add dist) floors
  rw [zero_add] at upper
  have nonneg : 0 ≤ deficit levelMeasure W :=
    integral_nonneg (fun _ => le_max_right ..)
  have floor := (deficit_zero levelMeasure hw.meas hw.range).mp (upper.antisymm nonneg)
  have large n : 1/50 < kernelBeta levelMeasure (V n) := by
    dsimp [V]
    rw [relabel_minimum levelMeasure (e n) (near n).1]
    exact bad _
  have cost : Tendsto (fun n => kernelBeta levelMeasure (V n)) atTop
      (𝓝 (kernelBeta levelMeasure W)) := by
    apply squeeze_discrepancy (L:=1/2) dist
    intro n
    have test := beta_cut_bound levelMeasure (hv n).meas hw.meas (hv n).range hw.range (cut n)
    linarith only [test]
  have expensive := le_of_tendsto_of_tendsto' tendsto_const_nhds cost (fun n => (large n).le)
  refine ⟨W,hw,floor,?_,expensive⟩
  by_contra! high
  exact exclude_pentagon sample pentagon hw V hv large dist cut
    (high_independence sample hw floor high expensive)
end
end SparseHalfSuite.Graphon.Third
#print axioms SparseHalfSuite.Graphon.Third.rectangles_add
#print axioms SparseHalfSuite.Graphon.Third.exclude_pentagon
#print axioms SparseHalfSuite.Graphon.Third.deficit_obstruction
