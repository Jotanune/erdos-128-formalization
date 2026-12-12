import Universal.Moments

/-! Row-centering preserves the mass. Double-centering also preserves
the pointwise expectation. The trace computation uses only energy identities. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : V → ℝ}

def row (G : SimpleGraph V) (μ : V → ℝ) (v x : V) :=
  restricted μ (neighborSites G v) x - weightedDegree G μ v * μ x

def center (G : SimpleGraph V) (μ : V → ℝ) (v x : V) :=
  row G μ v x - bias G μ x

theorem row_mass (G : SimpleGraph V) (hμ : Normalized μ) (v : V) :
    ∑ x, row G μ v x = 0 := by
  simp only [row,Finset.sum_sub_distrib,← Finset.mul_sum,hμ.2,mul_one]
  rw [sub_eq_zero]
  rfl

theorem row_mean (G : SimpleGraph V) (μ : V → ℝ) (x : V) :
    lawMean μ (fun v => row G μ v x) = bias G μ x := by
  have he : lawMean μ (fun v => restricted μ (neighborSites G v) x) =
      weightedDegree G μ x * μ x := by
    unfold lawMean weightedDegree
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    simp [restricted,neighborSites,G.adj_comm v x,ite_mul,mul_ite]
  simp only [row,lawMean_sub,he,mean_right,avg_degree,bias]
  ring

theorem bias_mass (G : SimpleGraph V) (hμ : Normalized μ) :
    ∑ x, bias G μ x = 0 := by
  simp only [bias,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hμ.2,
    weighted_degree_average,density,one_mul,sub_self]

theorem center_mass (G : SimpleGraph V) (hμ : Normalized μ) (v : V) :
    ∑ x, center G μ v x = 0 := by
  simp only [center,Finset.sum_sub_distrib,row_mass G hμ,bias_mass G hμ,sub_self]

theorem center_mean (G : SimpleGraph V) (hμ : Normalized μ) (x : V) :
    lawMean μ (fun v => center G μ v x) = 0 := by
  simp only [center,lawMean_sub,row_mean,lawMean_const hμ,sub_self]

theorem row_energy (tf : TriangleFree G) (μ : V → ℝ) (v : V) :
    energy G (row G μ v) = weightedDegree G μ v ^ 2 * energy G μ -
      weightedDegree G μ v * neighborSecondDegree G μ v := by
  unfold row
  rw [energy_sub,energy_scale,interaction_scale,interaction_symm,interaction_neighborhood,
    energy_restricted_independent G μ _ (neighborhood_independent G tf v)]
  ring

theorem row_cost (tf : TriangleFree G) (μ : V → ℝ) :
    lawMean μ (fun v => energy G (row G μ v)) =
      second G μ * energy G μ - 2*energy G (tilted G μ) := by
  simp only [row_energy tf,lawMean_sub,mean_right]
  congr 1
  rw [← weighted_degree_average]
  change (∑ v, μ v * (weightedDegree G μ v * neighborSecondDegree G μ v)) = _
  apply Finset.sum_congr rfl
  intro v _
  rw [← mul_assoc]
  rfl

/-- This is the cubic trace identity without introducing matrix notation. -/
theorem center_cost (tf : TriangleFree G) (hμ : Normalized μ) :
    2 * lawMean μ (fun v => energy G (center G μ v)) =
      -3 * (2*energy G (tilted G μ)) + 3*density G μ*second G μ - density G μ ^ 3 := by
  have hi : lawMean μ (fun v => interaction G (row G μ v) (bias G μ)) =
      2 * energy G (bias G μ) := by
    simp_rw [interaction_symm G _ (bias G μ)]
    rw [mean_interaction]
    simp only [row_mean,interaction_self]
  unfold center
  simp only [energy_sub,lawMean_add,lawMean_sub,row_cost tf,hi,
    lawMean_const hμ,bias_energy,density]
  ring

theorem center_bound {D : ℝ} (tf : TriangleFree G) (hμ : Normalized μ)
    (hh : ∀ v, weightedDegree G μ v ≤ D) :
    2*lawMean μ (fun v => energy G (center G μ v)) ≤
      -(density G μ)^3 + 3*density G μ*(D-density G μ)^2 := by
  have hi := tilted_bound hμ hh
  have ht := mul_le_mul_of_nonneg_left (variance_cap hμ hh)
    (sub_nonneg.mpr (density_le hμ hh))
  rw [center_cost tf hμ]
  unfold variance at *
  linarith only [hi,ht]

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.center_cost
