import Universal.Sampling

/-! The double-centred law when the quota fraction z ≤ 1/3 and
every remaining neighbourhood has mass at most z. -/
namespace L128.Universal.Fill
open Erdos128
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {μ : V → ℝ} {z : ℝ}

theorem centered_scalar {r z : ℝ} (hr : r ≤ z) :
    z^2*r + (-r^3 + 3*r*(z-r)^2)/4 ≤ 3*z^3/4 := by
  have ht := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2*(z-r)^2+z^2 by positivity)
  linarith only [ht]

theorem small_quota (tf : TriangleFree G) (hμ : Normalized μ)
    (hz : z ≤ 1/3) (hd : ∀ v, weightedDegree G μ v ≤ z) :
    Model G μ z z (3*z^3/8) := by
  let F : V → V → ℝ := fun v x => z*μ x + 1/2*center G μ v x
  have hr := density_le hμ hd
  have hr₀ : 0 ≤ density G μ := mul_nonneg (by norm_num) (energy_nonneg G hμ.1)
  have hf (v : V) : PhysicalPortion μ z (F v) := by
    constructor
    · intro x
      let e : ℝ := if G.Adj v x then 1 else 0
      have he : 0 ≤ e ∧ e ≤ 1 := by unfold e; split_ifs <;> norm_num
      let t := z + (e-weightedDegree G μ v-weightedDegree G μ x+density G μ)/2
      have ht : 0 ≤ t ∧ t ≤ 1 := by
        unfold t
        constructor
        · linarith only [he.1,hd v,hd x,hr₀]
        · linarith only [he.2,degree_nonneg G hμ v,degree_nonneg G hμ x,hr,hz]
      have heq : F v x = t * μ x := by
        unfold F t e center row restricted neighborSites bias
        simp only [Set.mem_setOf_eq]
        split_ifs <;> ring
      rw [heq]
      exact ⟨mul_nonneg ht.1 (hμ.1 x),mul_le_of_le_one_left (hμ.1 x) ht.2⟩
    · simp only [F,Finset.sum_add_distrib,← Finset.mul_sum,hμ.2,
        center_mass G hμ,mul_one,mul_zero,add_zero]
  refine ⟨V,inferInstance,μ,F,hμ,hf,?_,?_⟩
  · intro x
    simp only [F,lawMean_add,lawMean_const hμ,lawMean_smul,center_mean G hμ,mul_zero,add_zero]
  · have hi : lawMean μ (fun v => interaction G (fun x => z*μ x) (center G μ v)) = 0 := by
      rw [mean_interaction]
      simp only [center_mean G hμ,interaction_zero]
    unfold F
    simp only [energy_affine,lawMean_add,lawMean_const hμ,lawMean_smul,hi,energy_scale]
    have hc := center_bound tf hμ hd
    have hu := centered_scalar hr
    unfold density at *
    linarith only [hc,hu]

theorem proportional_quota (hμ : Normalized μ) (hz : 0 ≤ z) (hu : z ≤ 1)
    (hd : density G μ ≤ 3*z/4) : Model G μ z z (3*z^3/8) := by
  apply Model.deterministic
  · refine ⟨fun v => ⟨mul_nonneg hz (hμ.1 v),mul_le_of_le_one_left (hμ.1 v) hu⟩,?_⟩
    rw [← Finset.mul_sum,hμ.2,mul_one]
  · unfold density at hd
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg z)]

end
end L128.Universal.Fill
#print axioms L128.Universal.Fill.small_quota
