import Region.Cut

/-! R609. The BCL theorem, when needed, is an explicit hypothesis. -/
noncomputable section
open scoped Classical
open Erdos128
namespace L128
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem MaxCut.U_upper (h : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) (r : V) :
    let Y := restricted w S
    let a := weightedDegree G Y r
    let U := neighborSecondDegree G Y r
    U ≤ energy G Y ∧ U ≤ a/5 ∧ U ≤ (setMass w S-a)/5 := by
  let Y := restricted w S
  let N := neighborSites G r
  let D := weightedDegree G Y
  have hw' := positiveNormalized_normalized hw
  have hY (v : V) : 0 ≤ Y v := side_nonneg hw' _ _
  have bound (T : Set V) : (∑ v, restricted Y T v * D v) ≤ (∑ v, restricted Y T v) / 5 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ S
    · have hD : D v < 1/5 := h.internal_lt hw tf ce hv
      have hT : 0 ≤ restricted Y T v := by
        unfold restricted
        split_ifs
        · exact hY v
        · exact le_rfl
      linarith only [mul_le_mul_of_nonneg_left hD.le hT]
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
    change neighborSecondDegree G Y r ≤ (setMass w S - weightedDegree G Y r)/5
    linarith only [hj,hb,he,bound Nᶜ]⟩

namespace R609

theorem point {y j a b U : ℝ} (hk : 0 ≤ y/2-5*j)
    (hab : b ≤ a) (hd : a+b ≤ 2/5) (hb : 0 ≤ b)
    (h₁ : U ≤ j) (h₂ : U ≤ a/5) (h₃ : U ≤ (y-a)/5) :
    (y/2-5*j)*b ≤ a*((y+2/5)/2-a)-U := by
  rcases le_or_gt a (5*j) with h|h
  · linarith only [h₂, mul_nonneg (show 0 ≤ a from hb.trans hab) (sub_nonneg.mpr h),
      mul_nonneg hk (sub_nonneg.mpr hab)]
  rcases le_or_gt a (y-5*j) with ht|ht
  · rcases le_or_gt a (1/5) with ha|ha
    · linarith only [h₁, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr ha),
        mul_nonneg hk (sub_nonneg.mpr hab)]
    · linarith only [h₁, mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr ht),
        mul_nonneg hk (sub_nonneg.mpr hd)]
  · have hm : 0 ≤ 2/5-a := by linarith
    linarith only [h₃, mul_nonneg hm (sub_nonneg.mpr ht.le), mul_nonneg hk (sub_nonneg.mpr hd)]

theorem XX (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w)
    (hk : 0 ≤ setMass w S/2-5*energy G (restricted w S)) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let y := setMass w S
    3*(y-2/5)*interaction G X Y + 6*(y-10*energy G Y)*energy G X ≤ height G w S := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let y := setMass w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  let U := neighborSecondDegree G Y
  let k := y/2-5*energy G Y
  have hw' := positiveNormalized_normalized hw
  have hp (v : V) :
      k*(X v*b v) ≤ (y+2/5)/2*(X v*a v) - X v*(a v)^2 - X v*U v := by
    by_cases hv : v ∈ S
    · simp [X,restricted,hv]
    have hd : a v + b v ≤ 2/5 := by
      exact (sides_degree G w S v).le.trans (ce.degree_lt tf hw' v).le
    obtain ⟨h₁,h₂,h₃⟩ := mc.U_upper hw tf ce v
    have hpt : k*b v ≤ a v*((y+2/5)/2-a v)-U v :=
      point hk (mc.outside hw hv) hd (side_degree_nonneg G hw' Sᶜ v) h₁ h₂ h₃
    have hx : 0 ≤ X v := side_nonneg hw' _ _
    linarith only [mul_le_mul_of_nonneg_left hpt hx]
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hi
  have hu : (∑ v, X v*b v) = 2*energy G X := weighted_degree_average G X
  have hc : (∑ v, X v*a v) = interaction G X Y :=
    (interaction_eq_degree_sum G Y X).symm.trans (completion_interaction_comm G Y X)
  have hs : (∑ v, X v*U v) = lawMean Y (fun v => a v*b v) := U_swap G X Y
  rw [hu,hc,hs] at hi
  change 3*(y-2/5)*interaction G X Y + 6*(y-10*energy G Y)*energy G X ≤
    6*(y*interaction G X Y - (∑ v, X v*(a v)^2) - lawMean Y (fun v => a v*b v))
  unfold k at hi
  linarith only [hi]

theorem floor_of_cut_cost (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) (hy : 1/2 ≤ setMass w S)
    (cost : vertexCutCost G w S ≤ 2/47) : L < height G w S := by
  have hw' := positiveNormalized_normalized hw
  obtain ⟨hj,hm⟩ := ce.profiles hw' hy
  have hu := energy_nonneg G (side_nonneg hw' Sᶜ)
  unfold vertexCutCost at cost
  exact lower hy hj (mc.cross hw) hu (by linarith only [cost]) hm
    (XX mc hw tf ce (by linarith only [cost,hu,hy]))

theorem floor_of_BCL {n₀ : ℕ} (bcl : LargeOrderCutBound.{u} (2/47) n₀)
    (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) (hy : 1/2 ≤ setMass w S) :
    L < height G w S := by
  obtain ⟨T,ht⟩ := normalized_cut_bound_of_large_order _ _ bcl G tf w (positiveNormalized_normalized hw)
  exact floor_of_cut_cost mc hw tf ce hy ((mc T).trans ht)

theorem R1_of_BCL {n₀ : ℕ} (bcl : LargeOrderCutBound.{u} (2/47) n₀)
    (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (hy : 1/2 ≤ setMass w S)
    (hr : R1 (height G w S)) : HasHalfAtMost G w (1/50) := by
  by_contra hn
  have ce : StrictCE G w := fun f hf => lt_of_not_ge (fun he => hn ⟨f,hf,he⟩)
  have hl := floor_of_BCL bcl mc hw tf ce hy
  have hu := hr.2
  unfold cap at hu
  linarith only [hl,hu,above_R1]

end R609
end L128
#print axioms L128.R609.floor_of_cut_cost
#print axioms L128.R609.R1_of_BCL
