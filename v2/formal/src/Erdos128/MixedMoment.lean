import Erdos128.OriginalMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- Linear cost; c is a price, whereas f is the occupied mass. -/
def linearCost (c f : V → ℝ) : ℝ := ∑ v, c v * f v

def neighborPrice (G : SimpleGraph V) (nu c : V → ℝ) (v : V) : ℝ :=
  ∑ u, if G.Adj v u then nu u * c u else 0

def MixedLowerBound (G : SimpleGraph V) (nu c : V → ℝ) (q t : ℝ) : Prop :=
  ∀ f, PhysicalPortion nu q f → t * q ≤ energy G f + linearCost c f

theorem linearCost_scale (c f : V → ℝ) (a : ℝ) :
    linearCost c (fun v => a * f v) = a * linearCost c f := by
  unfold linearCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem linearCost_sub (c f g : V → ℝ) :
    linearCost c (fun v => f v - g v) = linearCost c f - linearCost c g := by
  simp [linearCost, mul_sub, Finset.sum_sub_distrib]

theorem complement_portion {nu f : V → ℝ} (hnu : Normalized nu) {p : ℝ}
    (hf : PhysicalPortion nu p f) : PhysicalPortion nu (1 - p) (fun v => nu v - f v) := by
  constructor
  · intro v
    change 0 ≤ nu v - f v ∧ nu v - f v ≤ nu v
    constructor <;> linarith [(hf.1 v).1, (hf.1 v).2]
  · rw [Finset.sum_sub_distrib, hnu.2, hf.2]

theorem interaction_complement (G : SimpleGraph V) (nu : V → ℝ) (S : Set V) :
    interaction G nu (restricted nu Sᶜ) = 2 * energy G nu - interaction G nu (restricted nu S) := by
  have hsum : (∑ v, restricted nu Sᶜ v * weightedDegree G nu v) +
      (∑ v, restricted nu S v * weightedDegree G nu v) = 2 * energy G nu := by
    rw [← Finset.sum_add_distrib, ← weighted_degree_average G nu]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [restricted, hv]
  rw [interaction_eq_degree_sum, interaction_eq_degree_sum]
  linarith

theorem cost_neighborhood (G : SimpleGraph V) (nu c : V → ℝ) (v : V) :
    linearCost c (restricted nu (neighborSites G v)) = neighborPrice G nu c v := by
  simp [linearCost, restricted, neighborSites, neighborPrice, mul_ite, mul_comm]

theorem cost_restriction_complement (nu c : V → ℝ) (S : Set V) :
    linearCost c (restricted nu Sᶜ) = linearCost c nu - linearCost c (restricted nu S) := by
  have hf : restricted nu Sᶜ = fun v => nu v - restricted nu S v := by
    funext v
    by_cases hv : v ∈ S <;> simp [restricted, hv]
  rw [hf, linearCost_sub]

def mixedHighProfile (G : SimpleGraph V) (nu : V → ℝ) (p : ℝ) (v : V) : V → ℝ :=
  fun u => ((1 - p) / weightedDegree G nu v) * restricted nu (neighborSites G v) u

def mixedLowProfile (G : SimpleGraph V) (nu : V → ℝ) (p : ℝ) (v : V) : V → ℝ :=
  fun u => nu u - lowPureProfile G nu p v u

theorem mixedHighProfile_feasible (G : SimpleGraph V) {nu : V → ℝ}
    (hnu : Normalized nu) (p : ℝ) (hp : p < 1) (v : V)
    (hd : 1 - p ≤ weightedDegree G nu v) :
    PhysicalPortion nu (1 - p) (mixedHighProfile G nu p v) := by
  have h := complement_portion hnu (highPureProfile_feasible G hnu p hp v hd)
  have hf : (fun u => nu u - highPureProfile G nu p v u) = mixedHighProfile G nu p v := by
    funext u
    unfold highPureProfile mixedHighProfile
    ring
  rwa [hf] at h

theorem mixedLowProfile_feasible (G : SimpleGraph V) {nu : V → ℝ}
    (hnu : Normalized nu) (p : ℝ) (hp : 0 < p) (v : V)
    (hd : weightedDegree G nu v ≤ 1 - p) :
    PhysicalPortion nu (1 - p) (mixedLowProfile G nu p v) :=
  complement_portion hnu (lowPureProfile_feasible G hnu p hp v hd)

theorem mixedHighProfile_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (p : ℝ) (v : V) : energy G (mixedHighProfile G nu p v) = 0 := by
  unfold mixedHighProfile
  rw [energy_scale, energy_restricted_independent G nu (neighborSites G v)
    (neighborhood_independent G hTF v)]
  ring

theorem mixedHighProfile_cost (G : SimpleGraph V) (nu c : V → ℝ) (p : ℝ) (v : V) :
    linearCost c (mixedHighProfile G nu p v) =
      ((1 - p) / weightedDegree G nu v) * neighborPrice G nu c v := by
  unfold mixedHighProfile
  rw [linearCost_scale, cost_neighborhood]

theorem mixedLowProfile_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (p : ℝ) (v : V) :
    energy G (mixedLowProfile G nu p v) =
      (1 - p / (1 - weightedDegree G nu v)) ^ 2 * energy G nu +
      (p / (1 - weightedDegree G nu v)) * (1 - p / (1 - weightedDegree G nu v)) *
        neighborSecondDegree G nu v := by
  let a := p / (1 - weightedDegree G nu v)
  have hf : mixedLowProfile G nu p v =
      fun u => nu u + (-a) * restricted nu (neighborSites G v)ᶜ u := by
    funext u
    dsimp [mixedLowProfile, lowPureProfile, a]
    ring
  rw [hf, energy_affine, neighborhood_complement_energy G hTF nu v,
    interaction_complement, interaction_neighborhood]
  dsimp [a]
  ring

theorem mixedLowProfile_cost (G : SimpleGraph V) (nu c : V → ℝ) (p : ℝ) (v : V) :
    linearCost c (mixedLowProfile G nu p v) =
      (p / (1 - weightedDegree G nu v)) * neighborPrice G nu c v +
      (1 - p / (1 - weightedDegree G nu v)) * linearCost c nu := by
  unfold mixedLowProfile
  rw [linearCost_sub]
  unfold lowPureProfile
  rw [linearCost_scale, cost_restriction_complement, cost_neighborhood]
  ring

/-- Only the coefficient a(1-a) is required nonnegative. Neither k nor the
linear price field is assumed to have a sign. -/
theorem scalar_mixed_low (p k mu e ell Z t d : ℝ) (hp0 : 0 < p)
    (hd : d ≤ 1 - p) (hpure : e ≤ mu - k * (1 - d) ^ 2)
    (hmixed : t * (1 - p) ≤
      (1 - p / (1 - d)) ^ 2 * mu +
      (p / (1 - d)) * (1 - p / (1 - d)) * e +
      (p / (1 - d)) * Z + (1 - p / (1 - d)) * ell) :
    t * d - ((ell + mu - t - k * p ^ 2) / p) * (1 - p - d) +
      k * (1 - p - d) ^ 2 ≤ Z := by
  have hden : 0 < 1 - d := by linarith
  let a := p / (1 - d)
  have ha0 : 0 ≤ a := div_nonneg (le_of_lt hp0) (le_of_lt hden)
  have ha1 : a ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hb : 0 ≤ a * (1 - a) := mul_nonneg ha0 (sub_nonneg.mpr ha1)
  have hproduct := mul_le_mul_of_nonneg_left hpure hb
  have hm : t * (1 - p) ≤ (1 - a) ^ 2 * mu + a * (1 - a) * e + a * Z + (1 - a) * ell := hmixed
  have hupper : t * (1 - p) ≤ (1 - a) ^ 2 * mu +
      a * (1 - a) * (mu - k * (1 - d) ^ 2) + a * Z + (1 - a) * ell := by
    linarith only [hm, hproduct]
  have hid : (1 - a) ^ 2 * mu + a * (1 - a) * (mu - k * (1 - d) ^ 2) +
      a * Z + (1 - a) * ell =
      (p * Z + (1 - p - d) * (ell + mu) - k * p * (1 - p - d) * (1 - d)) / (1 - d) := by
    dsimp [a]
    field_simp [ne_of_gt hden]
    ring
  rw [hid] at hupper
  have hscaled := (le_div_iff₀ hden).mp hupper
  have hgoal : t * d - ((ell + mu - t - k * p ^ 2) / p) * (1 - p - d) +
      k * (1 - p - d) ^ 2 =
      (p * t * d - (ell + mu - t - k * p ^ 2) * (1 - p - d) +
        p * k * (1 - p - d) ^ 2) / p := by
    field_simp [ne_of_gt hp0]
    ring
  rw [hgoal]
  apply (div_le_iff₀ hp0).mpr
  nlinarith only [hscaled]

theorem mixed_high_lower (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p : ℝ) (hp1 : p < 1)
    (c : V → ℝ) (t : ℝ) (hMixed : MixedLowerBound G nu c (1 - p) t)
    (v : V) (hd : 1 - p ≤ weightedDegree G nu v) :
    t * weightedDegree G nu v ≤ neighborPrice G nu c v := by
  have hq : 0 < 1 - p := by linarith
  have hden : 0 < weightedDegree G nu v := by linarith
  have h := hMixed (mixedHighProfile G nu p v) (mixedHighProfile_feasible G hnu p hp1 v hd)
  rw [mixedHighProfile_energy G hTF, mixedHighProfile_cost] at h
  have hid : ((1 - p) / weightedDegree G nu v) * neighborPrice G nu c v =
      ((1 - p) * neighborPrice G nu c v) / weightedDegree G nu v := by ring
  simp only [zero_add] at h
  rw [hid] at h
  have hs := (le_div_iff₀ hden).mp h
  have hs' : (1 - p) * (t * weightedDegree G nu v) ≤ (1 - p) * neighborPrice G nu c v := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hs
  exact (mul_le_mul_left hq).mp hs'

def mixedCoefficient (G : SimpleGraph V) (nu c : V → ℝ) (p k t : ℝ) : ℝ :=
  (linearCost c nu + energy G nu - t - k * p ^ 2) / p

theorem mixed_pointwise_lower (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hPure : PortionLowerBound G nu p k) (c : V → ℝ) (t : ℝ)
    (hMixed : MixedLowerBound G nu c (1 - p) t) (v : V) :
    t * weightedDegree G nu v - mixedCoefficient G nu c p k t *
      max (1 - p - weightedDegree G nu v) 0 +
      k * (max (1 - p - weightedDegree G nu v) 0) ^ 2 ≤ neighborPrice G nu c v := by
  by_cases hd : weightedDegree G nu v ≤ 1 - p
  · have h := hMixed (mixedLowProfile G nu p v) (mixedLowProfile_feasible G hnu p hp0 v hd)
    rw [mixedLowProfile_energy G hTF, mixedLowProfile_cost] at h
    have hs := scalar_mixed_low p k (energy G nu) (neighborSecondDegree G nu v)
      (linearCost c nu) (neighborPrice G nu c v) t (weightedDegree G nu v)
      hp0 hd (pure_low_bound G hTF hnu p k hp0 hPure v hd)
      (by simpa only [add_assoc] using h)
    have hm : max (1 - p - weightedDegree G nu v) 0 = 1 - p - weightedDegree G nu v :=
      max_eq_left (by linarith)
    simpa only [mixedCoefficient, hm] using hs
  · have hd' : 1 - p ≤ weightedDegree G nu v := le_of_lt (lt_of_not_ge hd)
    have h := mixed_high_lower G hTF hnu p hp1 c t hMixed v hd'
    have hm : max (1 - p - weightedDegree G nu v) 0 = 0 := max_eq_right (by linarith)
    simpa [hm] using h

theorem weighted_price_fubini (G : SimpleGraph V) (nu c : V → ℝ) :
    (∑ v, nu v * neighborPrice G nu c v) = ∑ v, nu v * (weightedDegree G nu v * c v) := by
  let h : V → ℝ := fun v => nu v * c v
  have hsym : interaction G h nu = interaction G nu h := by
    unfold interaction
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hleft : (∑ v, nu v * neighborPrice G nu c v) = interaction G h nu := by
    rw [interaction_eq_degree_sum]
    rfl
  rw [hleft, hsym, interaction_eq_degree_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp [h]
  ring

def M3Budget (G : SimpleGraph V) (nu c : V → ℝ) (p k t : ℝ) : ℝ :=
  ∑ v, nu v * (weightedDegree G nu v * c v - t * weightedDegree G nu v +
    mixedCoefficient G nu c p k t * max (1 - p - weightedDegree G nu v) 0 -
    k * (max (1 - p - weightedDegree G nu v) 0) ^ 2)

theorem integrated_M3 (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hPure : PortionLowerBound G nu p k) (c : V → ℝ) (t : ℝ)
    (hMixed : MixedLowerBound G nu c (1 - p) t) : 0 ≤ M3Budget G nu c p k t := by
  have hs : 0 ≤ ∑ v, nu v * (neighborPrice G nu c v - t * weightedDegree G nu v +
      mixedCoefficient G nu c p k t * max (1 - p - weightedDegree G nu v) 0 -
      k * (max (1 - p - weightedDegree G nu v) 0) ^ 2) := by
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg (hnu.1 v)
    have h := mixed_pointwise_lower G hTF hnu p k hp0 hp1 hPure c t hMixed v
    linarith
  have heq : (∑ v, nu v * (neighborPrice G nu c v - t * weightedDegree G nu v +
      mixedCoefficient G nu c p k t * max (1 - p - weightedDegree G nu v) 0 -
      k * (max (1 - p - weightedDegree G nu v) 0) ^ 2)) = M3Budget G nu c p k t := by
    unfold M3Budget
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [weighted_price_fubini]
  rwa [heq] at hs

theorem degree_restricted (G : SimpleGraph V) (w : V → ℝ) (X : Set V) (v : V) :
    weightedDegree G (restricted w X) v = crossDegree G w X v := by
  unfold weightedDegree crossDegree
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ X <;> by_cases ha : G.Adj v u <;> simp [restricted, hu, ha]

def filledCutProfile (w : V → ℝ) (X : Set V) (f : V → ℝ) : V → ℝ :=
  fun v => restricted w X v + setMass w Xᶜ * f v

theorem filledCutProfile_feasible {w : V → ℝ} (hw : Normalized w)
    (X : Set V) (hy : (1 : ℝ) / 2 < setMass w Xᶜ) (f : V → ℝ)
    (hf : PhysicalPortion (normalizedOn w Xᶜ) (1 - 1 / (2 * setMass w Xᶜ)) f) :
    PhysicalHalf w (filledCutProfile w X f) := by
  have hy0 : 0 < setMass w Xᶜ := by linarith
  have hscale (v : V) : setMass w Xᶜ * normalizedOn w Xᶜ v = restricted w Xᶜ v := by
    unfold normalizedOn
    field_simp [ne_of_gt hy0]
  have hx : setMass w X = 1 - setMass w Xᶜ := by
    have h := setMass_complement hw X
    linarith
  constructor
  · intro v
    have hr : 0 ≤ restricted w X v := by
      by_cases hv : v ∈ X
      · simpa [restricted, hv] using hw.1 v
      · simp [restricted, hv]
    constructor
    · exact add_nonneg hr (mul_nonneg (le_of_lt hy0) (hf.1 v).1)
    · calc
        filledCutProfile w X f v ≤ restricted w X v + restricted w Xᶜ v := by
          unfold filledCutProfile
          apply add_le_add_left
          calc
            setMass w Xᶜ * f v ≤ setMass w Xᶜ * normalizedOn w Xᶜ v :=
              mul_le_mul_of_nonneg_left (hf.1 v).2 (le_of_lt hy0)
            _ = restricted w Xᶜ v := hscale v
        _ = w v := by
          by_cases hv : v ∈ X <;> simp [restricted, hv]
  · simp only [filledCutProfile, Finset.sum_add_distrib, ← Finset.mul_sum, hf.2]
    change setMass w X + setMass w Xᶜ * (1 - 1 / (2 * setMass w Xᶜ)) = 1 / 2
    rw [hx]
    field_simp [ne_of_gt hy0]
    ring

theorem filledCutProfile_energy (G : SimpleGraph V) (w : V → ℝ) (X : Set V)
    (hy : 0 < setMass w Xᶜ) (f : V → ℝ) :
    energy G (filledCutProfile w X f) = energy G (restricted w X) +
      (setMass w Xᶜ) ^ 2 * (energy G f +
        linearCost (fun v => crossDegree G w X v / setMass w Xᶜ) f) := by
  have hc : interaction G (restricted w X) f =
      setMass w Xᶜ * linearCost (fun v => crossDegree G w X v / setMass w Xᶜ) f := by
    rw [interaction_eq_degree_sum]
    unfold linearCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_restricted]
    field_simp [ne_of_gt hy]
    ring
  unfold filledCutProfile
  rw [energy_affine, hc]
  ring

theorem mixed_lower_from_original (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T) (X : Set V)
    (hy : (1 : ℝ) / 2 < setMass w Xᶜ) :
    MixedLowerBound G (normalizedOn w Xᶜ)
      (fun v => crossDegree G w X v / setMass w Xᶜ)
      (1 - 1 / (2 * setMass w Xᶜ))
      ((T - energy G (restricted w X)) /
        ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ)))) := by
  intro f hf
  have hy0 : 0 < setMass w Xᶜ := by linarith
  have hy2 : 0 < (setMass w Xᶜ) ^ 2 := by positivity
  have hden : 0 < 2 * setMass w Xᶜ := by positivity
  have hp : (1 : ℝ) / (2 * setMass w Xᶜ) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hq : 0 < 1 - 1 / (2 * setMass w Xᶜ) := by linarith
  have h := hNo (filledCutProfile w X f) (filledCutProfile_feasible hw X hy f hf)
  rw [filledCutProfile_energy G w X hy0] at h
  have hs : (T - energy G (restricted w X)) / (setMass w Xᶜ) ^ 2 ≤
      energy G f + linearCost (fun v => crossDegree G w X v / setMass w Xᶜ) f := by
    apply (div_le_iff₀ hy2).mpr
    nlinarith only [h]
  have hid : ((T - energy G (restricted w X)) /
      ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ)))) *
      (1 - 1 / (2 * setMass w Xᶜ)) =
      (T - energy G (restricted w X)) / (setMass w Xᶜ) ^ 2 := by
    rw [← div_div]
    exact div_mul_cancel₀ _ (ne_of_gt hq)
  rw [hid]
  exact hs

theorem original_M3 (G : SimpleGraph V) (hTF : TriangleFree G) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T) (X : Set V)
    (hy : (1 : ℝ) / 2 < setMass w Xᶜ) :
    0 ≤ M3Budget G (normalizedOn w Xᶜ)
      (fun v => crossDegree G w X v / setMass w Xᶜ)
      (1 / (2 * setMass w Xᶜ)) (4 * T)
      ((T - energy G (restricted w X)) /
        ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ)))) := by
  have hy0 : 0 < setMass w Xᶜ := by linarith
  have hden : 0 < 2 * setMass w Xᶜ := by positivity
  have hp0 : 0 < (1 : ℝ) / (2 * setMass w Xᶜ) := one_div_pos.mpr hden
  have hp1 : (1 : ℝ) / (2 * setMass w Xᶜ) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  exact integrated_M3 G hTF (normalizedOn_normalized w hw.1 Xᶜ hy0)
    (1 / (2 * setMass w Xᶜ)) (4 * T) hp0 hp1
    (portion_lower_from_original G hw T hNo Xᶜ hy)
    (fun v => crossDegree G w X v / setMass w Xᶜ)
    ((T - energy G (restricted w X)) /
      ((setMass w Xᶜ) ^ 2 * (1 - 1 / (2 * setMass w Xᶜ))))
    (mixed_lower_from_original G hw T hNo X hy)

end Erdos128
