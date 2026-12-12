import Region.R609

/-! No external bipartisation bound. Keep the roots on Y in the comparison
with neighbourhood cuts. This produces the same mixed X moment with the
opposite sign from the two-sided estimate for U. -/
noncomputable section
open scoped Classical
open Erdos128
namespace L128
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

theorem MaxCut.neighbour (mc : MaxCut G w S) (tf : TriangleFree G) (v : V) :
    neighborSecondDegree G w v ≤ interaction G (restricted w Sᶜ) (restricted w S) := by
  have hc := mc (neighborSites G v)
  unfold vertexCutCost at hc
  rw [energy_restricted_independent G w _ (neighborhood_independent G tf v),
      neighborhood_complement_energy G tf w v] at hc
  linarith only [hc,energy_partition G w S]

theorem MaxCut.root_budget (mc : MaxCut G w S) (tf : TriangleFree G) (hw : Normalized w) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let a := weightedDegree G Y
    let b := weightedDegree G X
    lawMean X (fun v => a v*b v) + lawMean Y (fun v => (a v)^2) ≤ height G w S/6 := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  let C := interaction G X Y
  have h : lawMean Y (neighborSecondDegree G w) ≤ setMass w S * C := by
    change (∑ v, Y v * neighborSecondDegree G w v) ≤ (∑ v, Y v) * C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (mc.neighbour tf v)
      (side_nonneg hw _ v)
  have he : lawMean Y (neighborSecondDegree G w) =
      lawMean X (fun v => (a v)^2) + lawMean Y (fun v => a v*b v) +
      (lawMean X (fun v => a v*b v) + lawMean Y (fun v => (a v)^2)) := by
    rw [U_swap]
    unfold lawMean
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hd : a v + b v = weightedDegree G w v := sides_degree G w S v
    have hwv : X v + Y v = w v := by
      by_cases hv : v ∈ S <;> simp [X,Y,restricted,hv]
    change w v * (weightedDegree G w v * a v) = _
    rw [← hd,← hwv]
    ring
  rw [he] at h
  change lawMean X (fun v => a v*b v) + lawMean Y (fun v => (a v)^2) ≤ 6*(setMass w S*C - lawMean X (fun v => (a v)^2) -
    lawMean Y (fun v => a v*b v))/6
  linarith only [h]

theorem MaxCut.kappa (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) :
    0 ≤ setMass w S/2-5*energy G (restricted w S) := by
  let Y := restricted w S
  have hp (v : V) : Y v * weightedDegree G Y v ≤ Y v * (1/5) := by
    by_cases hv : v ∈ S
    · exact mul_le_mul_of_nonneg_left (mc.internal_lt hw tf ce hv).le
        (side_nonneg (positiveNormalized_normalized hw) _ _)
    · simp [Y,restricted,hv]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun v _ => hp v
  rw [weighted_degree_average,← Finset.sum_mul] at hi
  change 0 ≤ (∑ v, Y v)/2-5*energy G Y
  linarith only [hi]

theorem point_two {y a b U : ℝ} (hab : b ≤ a) (hd : a+b ≤ 2/5) (hb : 0 ≤ b)
    (h₂ : U ≤ a/5) (h₃ : U ≤ (y-a)/5) :
    (y-2/5)/2*a + y/2*b - a*b ≤ y*a-a^2-U := by
  rcases le_total a (y/2) with ha|ha
  · linarith only [h₂,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab)]
  · have hm : 0 ≤ 2/5-a+b := by linarith
    linarith only [h₃,mul_nonneg (sub_nonneg.mpr ha) hm]

theorem MaxCut.two_caps (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let y := setMass w S
    (y-2/5)/2*interaction G X Y + y*energy G X -
      lawMean X (fun v => weightedDegree G Y v * weightedDegree G X v) ≤ height G w S/6 := by
  let X := restricted w Sᶜ
  let Y := restricted w S
  let y := setMass w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  let U := neighborSecondDegree G Y
  have hw' := positiveNormalized_normalized hw
  have hp (v : V) :
      (y-2/5)/2*(X v*a v) + y/2*(X v*b v) - X v*(a v*b v) ≤
      y*(X v*a v) - X v*(a v)^2 - X v*U v := by
    by_cases hv : v ∈ S
    · simp [X,restricted,hv]
    have hd : a v + b v ≤ 2/5 := (sides_degree G w S v).le.trans (ce.degree_lt tf hw' v).le
    obtain ⟨_,h₂,h₃⟩ := mc.U_upper hw tf ce v
    have hpt : (y-2/5)/2*a v + y/2*b v - a v*b v ≤ y*a v-(a v)^2-U v :=
      point_two (mc.outside hw hv) hd (side_degree_nonneg G hw' Sᶜ v) h₂ h₃
    have hx : 0 ≤ X v := side_nonneg hw' _ _
    linarith only [mul_le_mul_of_nonneg_left hpt hx]
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hp v)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  have hu : (∑ v, X v*b v) = 2*energy G X := weighted_degree_average G X
  have hc : (∑ v, X v*a v) = interaction G X Y :=
    (interaction_eq_degree_sum G Y X).symm.trans (completion_interaction_comm G Y X)
  have hs : (∑ v, X v*U v) = lawMean Y (fun v => a v*b v) := U_swap G X Y
  rw [hu,hc,hs] at hi
  change (y-2/5)/2*interaction G X Y + y*energy G X -
    (∑ v, X v*(a v*b v)) ≤ 6*(y*interaction G X Y -
      (∑ v, X v*(a v)^2) - lawMean Y (fun v => a v*b v))/6
  linarith only [hi]

theorem second_tangent (G : SimpleGraph V) (Y : V → ℝ) (hy : ∀ v, 0 ≤ Y v) (c : ℝ) :
    4*c*energy G Y - c^2*(∑ v, Y v) ≤ lawMean Y (fun v => (weightedDegree G Y v)^2) := by
  have hp (v : V) : 2*c*(Y v*weightedDegree G Y v) - c^2 * Y v ≤
      Y v * (weightedDegree G Y v)^2 := by
    linarith only [mul_nonneg (hy v) (sq_nonneg (weightedDegree G Y v-c))]
  have hi := Finset.sum_le_sum (s := Finset.univ) fun v _ => hp v
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, weighted_degree_average] at hi
  unfold lawMean
  linarith only [hi]

theorem MaxCut.cancel (mc : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) (c : ℝ) :
    let X := restricted w Sᶜ
    let Y := restricted w S
    let y := setMass w S
    (y-2/5)/2*interaction G X Y + y*energy G X +
      4*c*energy G Y - c^2*y ≤ height G w S/3 := by
  have hw' := positiveNormalized_normalized hw
  have h := mc.root_budget tf hw'
  have k := mc.two_caps hw tf ce
  have l := second_tangent G _ (side_nonneg hw' S) c
  rw [show (∑ v, restricted w S v) = setMass w S by rfl] at l
  dsimp only at h k ⊢
  linarith only [h,k,l]

end L128
