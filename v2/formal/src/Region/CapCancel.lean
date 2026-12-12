import Region.NeighbourCuts

/-! The two-sided estimate with an arbitrary certified upper degree bound. -/
noncomputable section
open scoped Classical
open Erdos128
namespace L128
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem MaxCut.U_bound (h : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) {δ : ℝ} (hd : ∀ v, weightedDegree G w v ≤ δ) (r : V) :
    let Y := restricted w S
    let a := weightedDegree G Y r
    let U := neighborSecondDegree G Y r
    U ≤ energy G Y ∧ U ≤ a*(δ/2) ∧ U ≤ (setMass w S-a)*(δ/2) := by
  let Y := restricted w S
  let N := neighborSites G r
  let D := weightedDegree G Y
  have hw' := positiveNormalized_normalized hw
  have hY (v : V) : 0 ≤ Y v := side_nonneg hw' _ _
  have bound (T : Set V) : (∑ v, restricted Y T v * D v) ≤ (∑ v, restricted Y T v) * (δ/2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ S
    · have hD : D v ≤ δ/2 := by
        unfold D Y
        linarith only [h.inside hw hv,sides_degree G w S v,hd v]
      have hT : 0 ≤ restricted Y T v := by
        unfold restricted
        split_ifs
        · exact hY v
        · exact le_rfl
      linarith only [mul_le_mul_of_nonneg_left hD hT]
    · simp [restricted,Y,hv]
  have hU : (∑ v, restricted Y N v * D v) = neighborSecondDegree G Y r :=
    (interaction_eq_degree_sum G Y _).symm.trans (interaction_neighborhood G Y r)
  have ha : (∑ v, restricted Y N v) = weightedDegree G Y r := rfl
  have hpart (v : V) : restricted Y Nᶜ v + restricted Y N v = Y v := by
    by_cases hv : v ∈ N <;> simp [restricted,hv]
  have he : (∑ v, restricted Y Nᶜ v * D v) + neighborSecondDegree G Y r = 2*energy G Y := by
    rw [← hU, ← Finset.sum_add_distrib]
    simp only [← add_mul, hpart]
    exact weighted_degree_average G Y
  have hb : (∑ v, restricted Y Nᶜ v) + weightedDegree G Y r = setMass w S := by
    rw [← ha, ← Finset.sum_add_distrib]
    simp only [hpart]
    rfl
  have hj : neighborSecondDegree G Y r ≤ energy G Y := by
    have hh := energy_nonneg G (f := restricted Y Nᶜ) (by
      intro v
      unfold restricted
      split_ifs
      · exact hY v
      · exact le_rfl)
    rw [neighborhood_complement_energy G tf Y r] at hh
    exact sub_nonneg.mp hh
  exact ⟨hj, by rw [← hU, ← ha]; exact bound N, by
    change neighborSecondDegree G Y r ≤ (setMass w S - weightedDegree G Y r)*(δ/2)
    linarith only [hj,congrArg (fun z : ℝ => z*(δ/2)) hb,he,bound Nᶜ]⟩

theorem point_cap {y a b U δ : ℝ} (hab : b ≤ a) (hd : a+b ≤ δ) (hb : 0 ≤ b)
    (h₂ : U ≤ a*(δ/2)) (h₃ : U ≤ (y-a)*(δ/2)) :
    (y-δ)/2*a + y/2*b - a*b ≤ y*a-a^2-U := by
  rcases le_total a (y/2) with ha|ha
  · linarith only [h₂,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)]
  · have hm : 0 ≤ δ-a+b := by linarith
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr ha) hm]

theorem MaxCut.two_bounds (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) {δ : ℝ} (hδ : ∀ v, weightedDegree G w v ≤ δ) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let y := setMass w S
    (y-δ)/2*interaction G X Y + y*energy G X -
      lawMean X (fun v => weightedDegree G Y v * weightedDegree G X v) ≤ height G w S/6 := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let y := setMass w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  let U := neighborSecondDegree G Y
  have hw' := positiveNormalized_normalized hw
  have hp (v : V) :
      (y-δ)/2*(X v*a v) + y/2*(X v*b v) - X v*(a v*b v) ≤
      y*(X v*a v) - X v*(a v)^2 - X v*U v := by
    by_cases hv : v ∈ S
    · simp [X,restricted,hv]
    have hd : a v + b v ≤ δ := (sides_degree G w S v).le.trans (hδ v)
    obtain ⟨_,h₂,h₃⟩ := mc.U_bound hw tf hδ v
    have hpt : (y-δ)/2*a v + y/2*b v - a v*b v ≤ y*a v-(a v)^2-U v :=
      point_cap (mc.outside hw hv) hd (side_degree_nonneg G hw' Sᶜ v) h₂ h₃
    have hx : 0 ≤ X v := side_nonneg hw' _ _
    linarith only [mul_le_mul_of_nonneg_left hpt hx]
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  have hu : (∑ v, X v*b v) = 2*energy G X := weighted_degree_average G X
  have hc : (∑ v, X v*a v) = interaction G X Y :=
    (interaction_eq_degree_sum G Y X).symm.trans (completion_interaction_comm G Y X)
  have hs : (∑ v, X v*U v) = lawMean Y (fun v => a v*b v) := U_swap G X Y
  rw [hu,hc,hs] at hi
  change (y-δ)/2*interaction G X Y + y*energy G X -
    (∑ v, X v*(a v*b v)) ≤ 6*(y*interaction G X Y -
      (∑ v, X v*(a v)^2) - lawMean Y (fun v => a v*b v))/6
  linarith only [hi]

theorem MaxCut.cancel_bound (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) {δ : ℝ} (hδ : ∀ v, weightedDegree G w v ≤ δ) (c : ℝ) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let y := setMass w S
    (y-δ)/2*interaction G X Y + y*energy G X +
      4*c*energy G Y - c^2*y ≤ height G w S/3 := by
  have hw' := positiveNormalized_normalized hw
  have h := mc.root_budget tf hw'
  have k := mc.two_bounds hw tf hδ
  have l := second_tangent G _ (side_nonneg hw' S) c
  rw [show (∑ v, restricted w S v) = setMass w S by rfl] at l
  dsimp only at h k ⊢
  linarith only [h,k,l]

end L128
#print axioms L128.MaxCut.cancel_bound
