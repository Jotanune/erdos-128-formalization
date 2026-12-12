import Region.StrictCut

/-! Strictness of the two stability-cap products and the weak N475 projection. -/
namespace L128
open Erdos128 Universal.Fill
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem positive_product (f g : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (h : 0 < ∑ v, f v) (hg : ∀ v, 0 < g v) :
    0 < ∑ v, f v * g v := by
  have he : ∃ v, 0 < f v := by
    by_contra! hn
    exact h.not_ge (Finset.sum_nonpos (fun v _ => hn v))
  obtain ⟨v,hv⟩ := he
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hf a) (hg a).le)
    ⟨v,Finset.mem_univ _,mul_pos hv (hg v)⟩

theorem MaxCut.integrated (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) (ce : StrictCE G w)
    (hc : 2*energy G (restricted w S) < interaction G (restricted w Sᶜ) (restricted w S)) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    0 < (2/5)*(interaction G X Y - 2*energy G Y) -
       lawMean Y (fun v => (weightedDegree G X v)^2) +
       lawMean Y (fun v => (weightedDegree G Y v)^2) := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  have hw' := positiveNormalized_normalized hw
  have hn (v : V) : 0 ≤ Y v*(b v-a v) := by
    by_cases h : v ∈ S
    · exact mul_nonneg (side_nonneg hw' _ _) (sub_nonneg.mpr (mc.inside hw h))
    · simp [Y,restricted,h]
  have he : (∑ v, Y v*(b v-a v)) = interaction G X Y - 2*energy G Y := by
    simp only [mul_sub,Finset.sum_sub_distrib,b,a,weighted_degree_average,interaction_eq_degree_sum]
  have hg (v : V) : 0 < 2/5 - (a v+b v) := by
    change 0 < 2/5 - (weightedDegree G (restricted w S) v + weightedDegree G (restricted w Sᶜ) v)
    rw [sides_degree]
    exact sub_pos.mpr (ce.degree_lt tf hw' v)
  have hz := positive_product _ _ hn (he.symm ▸ sub_pos.mpr hc) hg
  change 0 < (2/5)*(interaction G X Y - 2*energy G Y) - (∑ v, Y v * (b v)^2) + (∑ v, Y v * (a v)^2)
  rw [← he,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  convert hz using 1
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem MaxCut.N475 (mc : MaxCut G w S) (tf : TriangleFree G) (hw : Normalized w) :
    lawMean w (fun v => weightedDegree G w v ^ 2) ≤
      interaction G (restricted w Sᶜ) (restricted w S) := by
  have hp := mean_mono hw.1 (mc.neighbour tf)
  rw [U_swap,lawMean_const hw] at hp
  simpa only [sq] using hp

end
end L128
#print axioms L128.MaxCut.integrated
#print axioms L128.MaxCut.N475
