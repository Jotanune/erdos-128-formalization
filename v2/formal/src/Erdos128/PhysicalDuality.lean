import Erdos128.MixedMoment
import Erdos128.NormalizedMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def lawMean (nu f : V → ℝ) : ℝ := ∑ v, nu v * f v

theorem lawMean_add (nu f g : V → ℝ) :
    lawMean nu (fun v => f v + g v) = lawMean nu f + lawMean nu g := by
  simp [lawMean, mul_add, Finset.sum_add_distrib]

theorem lawMean_sub (nu f g : V → ℝ) :
    lawMean nu (fun v => f v - g v) = lawMean nu f - lawMean nu g := by
  simp [lawMean, mul_sub, Finset.sum_sub_distrib]

theorem lawMean_smul (nu f : V → ℝ) (a : ℝ) :
    lawMean nu (fun v => a * f v) = a * lawMean nu f := by
  unfold lawMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem lawMean_const {nu : V → ℝ} (hnu : Normalized nu) (a : ℝ) :
    lawMean nu (fun _ => a) = a := by
  simp only [lawMean, ← Finset.sum_mul, hnu.2, one_mul]

/-- A majorant is required only at sites of positive mass. -/
theorem lawMean_le_on_support {nu : V → ℝ} (hnu : Normalized nu)
    (f : V → ℝ) (C : ℝ) (hpoint : ∀ v, 0 < nu v → f v ≤ C) :
    lawMean nu f ≤ C := by
  have hs : lawMean nu f ≤ lawMean nu (fun _ => C) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : 0 < nu v
    · exact mul_le_mul_of_nonneg_left (hpoint v hv) (hnu.1 v)
    · have hz : nu v = 0 := le_antisymm (le_of_not_gt hv) (hnu.1 v)
      simp [hz]
  rwa [lawMean_const hnu] at hs

def physicalDualValue (d W H F : V → ℝ) (r L a e B K N : ℝ) (v : V) : ℝ :=
  a * (d v - r) + e * (W v - L) + B * (H v - (d v - r) ^ 2) -
    K * (if (1 : ℝ) / 2 < W v then d v else 0) + N * F v

/-- Signed aggregation of the three moments; a and e have no sign constraint. -/
theorem physical_dual_budget {nu : V → ℝ} (hnu : Normalized nu)
    (d W H F : V → ℝ) (r L mu sigma a e B K N : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hd : lawMean nu d = r) (hW : lawMean nu W = L)
    (hM1 : 0 ≤ r * sigma + lawMean nu (fun v => H v - (d v - r) ^ 2))
    (hM2 : lawMean nu (fun v => if (1 : ℝ) / 2 < W v then d v else 0) ≤ mu)
    (hM3 : 0 ≤ lawMean nu F) :
    0 ≤ lawMean nu (physicalDualValue d W H F r L a e B K N) +
      B * r * sigma + K * mu := by
  have hz1 : lawMean nu (fun v => d v - r) = 0 := by
    rw [lawMean_sub, hd, lawMean_const hnu]
    ring
  have hz2 : lawMean nu (fun v => W v - L) = 0 := by
    rw [lawMean_sub, hW, lawMean_const hnu]
    ring
  have hb := mul_nonneg hB hM1
  rw [lawMean_sub] at hb
  have hk := mul_nonneg hK (sub_nonneg.mpr hM2)
  have hn := mul_nonneg hN hM3
  change 0 ≤ lawMean nu (fun v =>
    a * (d v - r) + e * (W v - L) + B * (H v - (d v - r) ^ 2) -
      K * (if (1 : ℝ) / 2 < W v then d v else 0) + N * F v) + B * r * sigma + K * mu
  simp only [lawMean_add, lawMean_sub, lawMean_smul, hz1, hz2,
    mul_zero, zero_add]
  nlinarith only [hb, hk, hn]

theorem centered_product_mean {nu : V → ℝ} (hnu : Normalized nu)
    (d W : V → ℝ) (r L : ℝ) (hd : lawMean nu d = r) (hW : lawMean nu W = L) :
    lawMean nu (fun v => (d v - r) * (W v - L)) =
      lawMean nu (fun v => d v * W v) - r * L := by
  have hpoint (v : V) : (d v - r) * (W v - L) =
      d v * W v - L * d v - r * W v + r * L := by ring
  simp only [hpoint, lawMean_add, lawMean_sub, lawMean_smul, lawMean_const hnu, hd, hW]
  ring

theorem physical_dual_jbound {nu : V → ℝ} (hnu : Normalized nu)
    (d W D : V → ℝ) (r L mu offset C : ℝ)
    (hd : lawMean nu d = r) (hW : lawMean nu W = L)
    (hbudget : 0 ≤ lawMean nu D + offset)
    (hpoint : ∀ v, 0 < nu v → D v - (d v - r) * (W v - L) ≤ C) :
    mu - lawMean nu (fun v => d v * W v) ≤ mu - r * L + C + offset := by
  have hs := lawMean_le_on_support hnu
    (fun v => D v - (d v - r) * (W v - L)) C hpoint
  rw [lawMean_sub, centered_product_mean hnu d W r L hd hW] at hs
  linarith

theorem physical_dual_abs_bound {nu : V → ℝ} (hnu : Normalized nu)
    (d W D : V → ℝ) (offset C : ℝ)
    (hbudget : 0 ≤ lawMean nu D + offset)
    (hpoint : ∀ v, 0 < nu v → D v + d v * |2 * W v - 1| ≤ C) :
    lawMean nu (fun v => d v * |2 * W v - 1|) ≤ C + offset := by
  have hs := lawMean_le_on_support hnu (fun v => D v + d v * |2 * W v - 1|) C hpoint
  rw [lawMean_add] at hs
  linarith

def graphMixedField (G : SimpleGraph V) (nu c : V → ℝ) (p k t : ℝ) (v : V) : ℝ :=
  weightedDegree G nu v * c v - t * weightedDegree G nu v +
    mixedCoefficient G nu c p k t * max (1 - p - weightedDegree G nu v) 0 -
    k * (max (1 - p - weightedDegree G nu v) 0) ^ 2

def graphDualValue (G : SimpleGraph V) (nu W c : V → ℝ)
    (p k t a e B K N : ℝ) : V → ℝ :=
  physicalDualValue (weightedDegree G nu) W
    (fun v => profileSlack (energy G nu) p k (weightedDegree G nu v))
    (graphMixedField G nu c p k t) (2 * energy G nu) (lawMean nu W) a e B K N

def graphDualOffset (G : SimpleGraph V) (nu : V → ℝ) (p k B K : ℝ) : ℝ :=
  B * (2 * energy G nu) * (((energy G nu - k * p ^ 2) / (1 - p)) - 2 * energy G nu) +
    K * energy G nu

theorem graph_dual_budget (G : SimpleGraph V) {nu : V → ℝ} (hnu : Normalized nu)
    (W c : V → ℝ) (p k t a e B K N : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hM1 : 0 ≤ M1Budget G nu p k)
    (hM2 : lawMean nu (fun v => if (1 : ℝ) / 2 < W v then weightedDegree G nu v else 0) ≤
      energy G nu) (hM3 : 0 ≤ M3Budget G nu c p k t) :
    0 ≤ lawMean nu (graphDualValue G nu W c p k t a e B K N) +
      graphDualOffset G nu p k B K := by
  simpa only [graphDualValue, graphDualOffset, add_assoc] using
    (physical_dual_budget hnu (weightedDegree G nu) W
    (fun v => profileSlack (energy G nu) p k (weightedDegree G nu v))
    (graphMixedField G nu c p k t) (2 * energy G nu) (lawMean nu W) (energy G nu)
    (((energy G nu - k * p ^ 2) / (1 - p)) - 2 * energy G nu)
    a e B K N hB hK hN (weighted_degree_average G nu) rfl hM1 hM2 hM3)

theorem degree_field_M2 (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (X Y : Set V)
    (hx : 0 < setMass w X) (hy : 0 < setMass w Y) :
    lawMean (normalizedOn w Y) (fun v => if (1 : ℝ) / 2 <
      weightedDegree G (normalizedOn w X) v then weightedDegree G (normalizedOn w Y) v
      else 0) ≤ energy G (normalizedOn w Y) := by
  have heq : lawMean (normalizedOn w Y) (fun v => if (1 : ℝ) / 2 <
      weightedDegree G (normalizedOn w X) v then weightedDegree G (normalizedOn w Y) v
      else 0) = normalizedHighMoment G w X Y := by
    unfold lawMean normalizedHighMoment
    apply Finset.sum_congr rfl
    intro v _
    simp only [degree_normalizedOn]
    by_cases hv : v ∈ Y
    · simp [hv, mul_ite]
    · simp [hv, normalizedOn_zero_off w Y hv]
  rw [heq, energy_normalizedOn G w Y hy]
  exact normalized_M2 G hTF w hw X Y hx hy

/-- The price field is identified with hW, rather than postulated. -/
theorem physical_price_field (G : SimpleGraph V) (w : V → ℝ) (X Y : Set V)
    (hx : 0 < setMass w X) (v : V) :
    crossDegree G w X v / setMass w Y =
      (setMass w X / setMass w Y) * weightedDegree G (normalizedOn w X) v := by
  rw [degree_normalizedOn]
  calc
    crossDegree G w X v / setMass w Y =
        (crossDegree G w X v / setMass w Y) * (setMass w X / setMass w X) := by
      rw [div_self (ne_of_gt hx), mul_one]
    _ = (setMass w X / setMass w Y) * (crossDegree G w X v / setMass w X) := by ring

theorem physical_price_mean (G : SimpleGraph V) (w : V → ℝ) (X Y : Set V)
    (hx : 0 < setMass w X) :
    linearCost (fun v => crossDegree G w X v / setMass w Y) (normalizedOn w Y) =
      (setMass w X / setMass w Y) *
        lawMean (normalizedOn w Y) (weightedDegree G (normalizedOn w X)) := by
  unfold linearCost lawMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change (crossDegree G w X v / setMass w Y) * normalizedOn w Y v = _
  rw [physical_price_field G w X Y hx v]
  ring

def cutDualValue (G : SimpleGraph V) (w : V → ℝ) (X : Set V)
    (T a e B K N : ℝ) : V → ℝ :=
  graphDualValue G (normalizedOn w Xᶜ) (weightedDegree G (normalizedOn w X))
    (fun v => crossDegree G w X v / setMass w Xᶜ)
    (1 / (2 * setMass w Xᶜ)) (4 * T)
    ((T - energy G (restricted w X)) /
      ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ)))) a e B K N

def cutDualOffset (G : SimpleGraph V) (w : V → ℝ) (X : Set V) (T B K : ℝ) : ℝ :=
  graphDualOffset G (normalizedOn w Xᶜ) (1 / (2 * setMass w Xᶜ)) (4 * T) B K

/-- All three moments are discharged from the same original graph and cut. -/
theorem original_dual_budget (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : 0 < setMass w X) (hy : (1 : ℝ) / 2 < setMass w Xᶜ)
    (a e B K N : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N) :
    0 ≤ lawMean (normalizedOn w Xᶜ) (cutDualValue G w X T a e B K N) +
      cutDualOffset G w X T B K := by
  have hy0 : 0 < setMass w Xᶜ := by linarith
  exact graph_dual_budget G (normalizedOn_normalized w hw.1 Xᶜ hy0)
    (weightedDegree G (normalizedOn w X)) (fun v => crossDegree G w X v / setMass w Xᶜ)
    (1 / (2 * setMass w Xᶜ)) (4 * T)
    ((T - energy G (restricted w X)) /
      ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ))))
    a e B K N hB hK hN (original_M1 G hTF hw T hNo Xᶜ hy)
    (degree_field_M2 G hTF w hw.1 X Xᶜ hx hy0) (original_M3 G hTF hw T hNo X hy)

/-- Exact Fubini for two different laws; no independence premise is added. -/
theorem neighbor_average_two_laws (G : SimpleGraph V) (nu pi : V → ℝ) :
    lawMean pi (neighborSecondDegree G nu) =
      lawMean nu (fun v => weightedDegree G nu v * weightedDegree G pi v) := by
  let f := fun v => nu v * weightedDegree G nu v
  have hs : interaction G f pi = interaction G pi f := by
    unfold interaction
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hl : lawMean pi (neighborSecondDegree G nu) = interaction G f pi := by
    rw [interaction_eq_degree_sum]
    rfl
  rw [hl, hs, interaction_eq_degree_sum]
  unfold lawMean
  apply Finset.sum_congr rfl
  intro v _
  dsimp [f]
  ring

def referenceResidualMean (G : SimpleGraph V) (nu pi : V → ℝ) : ℝ :=
  lawMean pi (fun b => energy G (restricted nu (neighborSites G b)ᶜ))

theorem reference_residual_mean_identity (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) {pi : V → ℝ} (hpi : Normalized pi) :
    referenceResidualMean G nu pi = energy G nu -
      lawMean nu (fun v => weightedDegree G nu v * weightedDegree G pi v) := by
  simp only [referenceResidualMean, neighborhood_complement_energy G hTF nu]
  rw [lawMean_sub, lawMean_const hpi, neighbor_average_two_laws]

theorem original_dual_jbound (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : 0 < setMass w X) (hy : (1 : ℝ) / 2 < setMass w Xᶜ)
    (a e B K N C : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hpoint : ∀ v, 0 < normalizedOn w Xᶜ v →
      cutDualValue G w X T a e B K N v -
        (weightedDegree G (normalizedOn w Xᶜ) v - 2 * energy G (normalizedOn w Xᶜ)) *
          (weightedDegree G (normalizedOn w X) v -
            lawMean (normalizedOn w Xᶜ) (weightedDegree G (normalizedOn w X))) ≤ C) :
    referenceResidualMean G (normalizedOn w Xᶜ) (normalizedOn w X) ≤
      energy G (normalizedOn w Xᶜ) - 2 * energy G (normalizedOn w Xᶜ) *
        lawMean (normalizedOn w Xᶜ) (weightedDegree G (normalizedOn w X)) +
          C + cutDualOffset G w X T B K := by
  have hy0 : 0 < setMass w Xᶜ := by linarith
  rw [reference_residual_mean_identity G hTF _ (normalizedOn_normalized w hw.1 X hx)]
  exact physical_dual_jbound (normalizedOn_normalized w hw.1 Xᶜ hy0)
    (weightedDegree G (normalizedOn w Xᶜ)) (weightedDegree G (normalizedOn w X))
    (cutDualValue G w X T a e B K N) (2 * energy G (normalizedOn w Xᶜ))
    (lawMean (normalizedOn w Xᶜ) (weightedDegree G (normalizedOn w X)))
    (energy G (normalizedOn w Xᶜ)) (cutDualOffset G w X T B K) C
    (weighted_degree_average G _) rfl
    (original_dual_budget G hTF hw T hNo X hx hy a e B K N hB hK hN) hpoint

theorem original_dual_abs_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : 0 < setMass w X) (hy : (1 : ℝ) / 2 < setMass w Xᶜ)
    (a e B K N C : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hpoint : ∀ v, 0 < normalizedOn w Xᶜ v →
      cutDualValue G w X T a e B K N v + weightedDegree G (normalizedOn w Xᶜ) v *
        |2 * weightedDegree G (normalizedOn w X) v - 1| ≤ C) :
    lawMean (normalizedOn w Xᶜ) (fun v => weightedDegree G (normalizedOn w Xᶜ) v *
      |2 * weightedDegree G (normalizedOn w X) v - 1|) ≤ C + cutDualOffset G w X T B K := by
  have hy0 : 0 < setMass w Xᶜ := by linarith
  exact physical_dual_abs_bound (normalizedOn_normalized w hw.1 Xᶜ hy0)
    (weightedDegree G (normalizedOn w Xᶜ)) (weightedDegree G (normalizedOn w X))
    (cutDualValue G w X T a e B K N) (cutDualOffset G w X T B K) C
    (original_dual_budget G hTF hw T hNo X hx hy a e B K N hB hK hN) hpoint

/-- The proportional portion proves the density lower bound required before
normalizing the degree-biased law; no positivity of T is needed here. -/
theorem original_normalized_energy_lower (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y) :
    4 * T ≤ energy G (normalizedOn w Y) := by
  have hy0 : 0 < setMass w Y := by linarith
  have hden : 0 < 2 * setMass w Y := by positivity
  let p := (1 : ℝ) / (2 * setMass w Y)
  have hp0 : 0 < p := one_div_pos.mpr hden
  have hp1 : p < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hnu := normalizedOn_normalized w hw.1 Y hy0
  have hf : PhysicalPortion (normalizedOn w Y) p (fun v => p * normalizedOn w Y v) := by
    constructor
    · intro v
      constructor
      · exact mul_nonneg hp0.le (hnu.1 v)
      · calc
          p * normalizedOn w Y v ≤ 1 * normalizedOn w Y v :=
            mul_le_mul_of_nonneg_right hp1.le (hnu.1 v)
          _ = normalizedOn w Y v := one_mul _
    · rw [← Finset.mul_sum, hnu.2, mul_one]
  have h := portion_lower_from_original G hw T hNo Y hy _ hf
  rw [energy_scale] at h
  apply (mul_le_mul_left (sq_pos_of_pos hp0)).mp
  nlinarith only [h]

theorem original_degree_mean_pos (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hT : 0 < T) (hNo : NoCheapHalf G w T)
    (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y) :
    0 < 2 * energy G (normalizedOn w Y) := by
  have h := original_normalized_energy_lower G hw T hNo Y hy
  linarith

end Erdos128
