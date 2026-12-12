import Erdos128.OriginalMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

theorem adjacent_degree_sum_le_one (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) {u v : V} (huv : G.Adj u v) :
    weightedDegree G nu u + weightedDegree G nu v ≤ 1 := by
  have h := adjacent_crossDegree_sum_le G hTF nu hnu.1 Set.univ huv
  simpa [crossDegree, setMass, weightedDegree, hnu.2] using h

/-- Summing the adjacent-degree budget around one vertex keeps the original
weights and does not divide by its degree. -/
theorem neighbor_second_degree_upper (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (u : V) :
    neighborSecondDegree G nu u ≤ (1 - weightedDegree G nu u) * weightedDegree G nu u := by
  have hpoint (v : V) :
      (if G.Adj u v then nu v * weightedDegree G nu v else 0) ≤
      (1 - weightedDegree G nu u) * (if G.Adj u v then nu v else 0) := by
    by_cases huv : G.Adj u v
    · simp only [if_pos huv]
      have hd : weightedDegree G nu v ≤ 1 - weightedDegree G nu u := by
        have h := adjacent_degree_sum_le_one G hTF hnu huv
        linarith
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd (hnu.1 v)
    · simp [huv]
  have hs := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hpoint v)
  rw [← Finset.mul_sum] at hs
  exact hs

theorem degree_second_moment_le_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) :
    (∑ v, nu v * (weightedDegree G nu v) ^ 2) ≤ energy G nu := by
  have hs := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (neighbor_second_degree_upper G hTF hnu v) (hnu.1 v))
  rw [weighted_second_moment_identity] at hs
  have hright : (∑ v, nu v * ((1 - weightedDegree G nu v) * weightedDegree G nu v)) =
      2 * energy G nu - ∑ v, nu v * (weightedDegree G nu v) ^ 2 := by
    have hpoint (v : V) : nu v * ((1 - weightedDegree G nu v) * weightedDegree G nu v) =
        nu v * weightedDegree G nu v - nu v * (weightedDegree G nu v) ^ 2 := by ring
    simp only [hpoint, Finset.sum_sub_distrib, weighted_degree_average G nu]
  rw [hright] at hs
  linarith

/-- A nonnegative finite variance, with the actual weighted degree mean 2E. -/
theorem degree_mean_square_le_second (G : SimpleGraph V) {nu : V → ℝ}
    (hnu : Normalized nu) :
    (2 * energy G nu) ^ 2 ≤ ∑ v, nu v * (weightedDegree G nu v) ^ 2 := by
  let r := 2 * energy G nu
  have hs : 0 ≤ ∑ v, nu v * (weightedDegree G nu v - r) ^ 2 :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hnu.1 v) (sq_nonneg _))
  have hpoint (v : V) : nu v * (weightedDegree G nu v - r) ^ 2 =
      nu v * (weightedDegree G nu v) ^ 2 - (2 * r) * (nu v * weightedDegree G nu v) +
      r ^ 2 * nu v := by ring
  have hid : (∑ v, nu v * (weightedDegree G nu v - r) ^ 2) =
      (∑ v, nu v * (weightedDegree G nu v) ^ 2) - r ^ 2 := by
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, weighted_degree_average G nu, hnu.2]
    dsimp [r]
    ring
  rw [hid] at hs
  dsimp [r] at hs
  linarith

/-- Weighted Mantel for arbitrary real nonnegative probability weights. -/
theorem weighted_mantel_normalized (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) : energy G nu ≤ (1 : ℝ) / 4 := by
  have hupper := degree_second_moment_le_energy G hTF hnu
  have hlower := degree_mean_square_le_second G hnu
  have hnonneg := energy_nonneg G hnu.1
  nlinarith [sq_nonneg (energy G nu - 1 / 4)]

theorem nonnegative_mass_zero {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hmass : (∑ v, w v) = 0) : ∀ v, w v = 0 := by
  intro v
  have hv : w v ≤ ∑ u, w u := Finset.single_le_sum (fun u _ => hw u) (Finset.mem_univ v)
  rw [hmass] at hv
  exact le_antisymm hv (hw v)

/-- Homogeneous weighted Mantel, including mass zero and an empty vertex type. -/
theorem weighted_mantel (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) : energy G w ≤ (∑ v, w v) ^ 2 / 4 := by
  by_cases hmass : (∑ v, w v) = 0
  · have hwzero : w = fun _ => 0 := funext (nonnegative_mass_zero hw hmass)
    rw [hwzero]
    simp [energy]
  · have hmass0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg (fun v _ => hw v)
    have hpos : 0 < ∑ v, w v := by
      by_contra h
      have hz : (∑ v, w v) = 0 := by linarith [le_of_not_gt h]
      exact hmass hz
    have hset : setMass w Set.univ = ∑ v, w v := by simp [setMass]
    have hsetpos : 0 < setMass w Set.univ := by simpa only [hset] using hpos
    have hnu := normalizedOn_normalized w hw Set.univ hsetpos
    have h := weighted_mantel_normalized G hTF hnu
    rw [energy_normalizedOn G w Set.univ hsetpos] at h
    have hrestriction : restricted w Set.univ = w := by
      funext v
      simp [restricted]
    rw [hrestriction, hset] at h
    have hsquare : 0 < (∑ v, w v) ^ 2 := by positivity
    have hs := (div_le_iff₀ hsquare).mp h
    nlinarith only [hs]

end Erdos128
