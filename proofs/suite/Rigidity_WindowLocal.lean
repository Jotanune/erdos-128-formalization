import Rigidity_WindowInterfaces

open MeasureTheory Set Filter Topology R3Spectral
namespace SparseHalfSuite.Graphon
open Minimum PathStructure Regular DegreeReduction FiniteCheck
noncomputable section

/-- Near a binary balanced model, cut discrepancy controls genuine edit
distance after refining the vertex cells. The target order enters quadratically. -/
theorem local_model_stability {k : ℕ} (H : Fin k → Fin k → Bool)
    (published : ∃ η,0<η ∧ DiscreteEditAt (realMatrix H) η)
    {W : ℝ × ℝ → ℝ} (model : balancedModel levelMeasure W H)
    (g : ℕ → WindowGraph) (w : ∀ n,V (g n).Sites) (P : ∀ n,Presentation (g n) (w n))
    {δ : ℕ → ℝ} (lim : Tendsto δ atTop (𝓝 0))
    (cut : ∀ n,rectBound levelMeasure (fun t => W t-(g n).step (P n).label t) (δ n)) :
    ∀ᶠ n in atTop,beta (matrixOf (g n).rel) (w n)≤1/50 := by
  obtain ⟨η,pos,localRule⟩ := published
  obtain ⟨c,hc,mass,eq⟩ := model
  have small : Tendsto (fun n => (k:ℝ)^2*δ n/2) atTop (𝓝 0) := by simpa using (lim.const_mul ((k:ℝ)^2)).div_const 2
  filter_upwards [small.eventually_lt_const pos] with n near
  let K := (g n).step (P n).label
  have reversed : rectBound levelMeasure (fun p => K p-realMatrix H (c p.1) (c p.2)) (δ n) := by
    intro S T hs ht
    have same : (∫ p in S ×ˢ T, K p-realMatrix H (c p.1) (c p.2) ∂(levelMeasure.prod levelMeasure)) =
        ∫ p in S ×ˢ T, -(W p-K p) ∂(levelMeasure.prod levelMeasure) :=
      integral_congr_ae (ae_restrict_of_ae (eq.mono fun p h => by dsimp;rw [h];ring))
    rw [same,integral_neg,abs_neg]
    exact cut n S T hs ht
  have numeric (i j) : realMatrix H i j=0 ∨ realMatrix H i j=1 := by cases b : H i j <;> simp [realMatrix,b]
  have estimate := binary_alignment levelMeasure c (fun i => hc (measurableSet_singleton i))
    (realMatrix H) numeric ((g n).step_meas (P n).meas) ((g n).step_range _) reversed
  apply step_edit_stability (P n) _ c hc mass pos localRule
  simp only [Fintype.card_fin] at estimate
  linarith only [estimate,near]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.local_model_stability

