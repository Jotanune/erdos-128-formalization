import Region.Surplus
import Region.NeighbourCuts

/-! R550. Move a vertex outside S and all of its neighbours in S at once.
The signed field has modulus at most w, so its energy certificate follows
from the actual maximum cut. No uniform positive lower bound on atoms. -/
namespace L128
open Erdos128 Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem MaxCut.atom550 (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) {r : V} (hr : r ∉ S) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let N := restricted Y (neighborSites G r)
    w r * weightedDegree G w r ≤ interaction G X N - interaction G Y N := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let N := restricted Y (neighborSites G r)
  let D := fun v => X v - Y v
  let F := fun v => D v + 2*N v
  have hw' := positiveNormalized_normalized hw
  have hh (v : V) : -w v ≤ F v + (-2)*singleMass r (w r) v ∧
      F v + (-2)*singleMass r (w r) v ≤ w v := by
    have hv := hw'.1 v
    by_cases h : v = r
    · subst v
      simp [F,D,X,Y,N,restricted,neighborSites,singleMass,hr]
      constructor <;> linarith
    · by_cases hs : v ∈ S <;> by_cases he : G.Adj r v <;>
        simp [F,D,X,Y,N,restricted,neighborSites,singleMass,h,hs,he,hv] 
      linarith
  have hf : weightedDegree G F r = weightedDegree G w r := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases ha : G.Adj r v
    · by_cases hs : v ∈ S <;>
        simp [F,D,X,Y,N,restricted,neighborSites,hs,ha]
      ring
    · simp [ha]
  have hD : energy G D = -surplus G w S := by
    rw [surplus_eq]
    unfold D
    rw [energy_sub]
    unfold X Y
    ring
  have hN : energy G N = 0 :=
    energy_restricted_independent G Y _ (neighborhood_independent G tf r)
  have he : interaction G D N = interaction G X N - interaction G Y N := by
    rw [interaction_symm G D N,interaction_symm G X N,interaction_symm G Y N]
    simp only [interaction_eq_degree_sum,D,sub_mul,Finset.sum_sub_distrib]
  have hF : energy G F = -surplus G w S + 2*(interaction G X N - interaction G Y N) := by
    unfold F
    rw [energy_affine,hD,hN,he]
    ring
  have h := mc.field _ hh
  rw [energy_affine,interaction_singleMass,hf,singleMass_energy,hF] at h
  change w r * weightedDegree G w r ≤ interaction G X N - interaction G Y N
  linarith only [h]

theorem MaxCut.gap550 (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) {r : V} (hr : r ∉ S) :
    w r * weightedDegree G w r ≤ interaction G (restricted w Sᶜ) (restricted w S) -
      2*energy G (restricted w S) := by
  apply (mc.atom550 tf hw hr).trans
  dsimp only
  rw [interaction_eq_degree_sum,interaction_eq_degree_sum,interaction_eq_degree_sum,
    ← weighted_degree_average,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ S
  · have hm := mul_le_mul_of_nonneg_left (mc.inside hw hv)
      (side_nonneg (positiveNormalized_normalized hw) S v)
    by_cases he : v ∈ neighborSites G r
    · simp only [restricted,he,if_true,le_refl]
    · rw [show restricted (restricted w S) (neighborSites G r) v = 0 by simp [restricted,he]]
      linarith only [hm]
  · simp [restricted,hv]

theorem MaxCut.strict_cross (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w)
    (hc : 0 < interaction G (restricted w Sᶜ) (restricted w S)) :
    2*energy G (restricted w S) < interaction G (restricted w Sᶜ) (restricted w S) := by
  have ht := hc
  rw [interaction_symm,interaction_eq_degree_sum] at ht
  by_contra! hn
  apply ht.not_ge
  apply Finset.sum_nonpos
  intro v _
  by_cases hv : v ∈ S
  · simp [restricted,hv]
  · have he := mc.gap550 tf hw hv
    have h₀ : weightedDegree G w v ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (hw.1 v)
      linarith only [he,hn]
    have h₁ : weightedDegree G (restricted w S) v ≤ 0 := by
      linarith only [h₀,sides_degree G w S v,
        side_degree_nonneg G (positiveNormalized_normalized hw) Sᶜ v]
    exact mul_nonpos_of_nonneg_of_nonpos (side_nonneg (positiveNormalized_normalized hw) _ _) h₁

theorem MaxCut.strictcut550 (mc : MaxCut G w S) (tf : TriangleFree G)
    (hw : PositiveNormalized w) (hy : 1/2 ≤ setMass w S) (ce : StrictCE G w) :
    let C := interaction G (restricted w Sᶜ) (restricted w S)
    2*energy G (restricted w S) < C ∧ 2*energy G (restricted w Sᶜ) < C := by
  have hj := (ce.profiles (positiveNormalized_normalized hw) hy).1
  have hc : 0 < interaction G (restricted w Sᶜ) (restricted w S) := by
    linarith only [hj,mc.cross hw,sq_nonneg (setMass w S)]
  have he : interaction G (restricted w Sᶜᶜ) (restricted w Sᶜ) =
      interaction G (restricted w Sᶜ) (restricted w S) := by
    rw [compl_compl,interaction_symm]
  refine ⟨mc.strict_cross tf hw hc,?_⟩
  exact (mc.compl.strict_cross tf hw (he.symm ▸ hc)).trans_eq he

end
end L128
#print axioms L128.MaxCut.atom550
#print axioms L128.MaxCut.strictcut550
