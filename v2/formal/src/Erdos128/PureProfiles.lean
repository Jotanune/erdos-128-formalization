import Erdos128.NormalizedMoment

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def PhysicalPortion (w : V → ℝ) (p : ℝ) (f : V → ℝ) : Prop :=
  (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧ ∑ u, f u = p

def PortionLowerBound (G : SimpleGraph V) (nu : V → ℝ) (p k : ℝ) : Prop :=
  ∀ f, PhysicalPortion nu p f → k * p ^ 2 ≤ energy G f

def neighborSites (G : SimpleGraph V) (v : V) : Set V := {u | G.Adj v u}

def neighborSecondDegree (G : SimpleGraph V) (nu : V → ℝ) (v : V) : ℝ :=
  ∑ u, if G.Adj v u then nu u * weightedDegree G nu u else 0

theorem setMass_complement {nu : V → ℝ} (hnu : Normalized nu) (S : Set V) :
    setMass nu Sᶜ = 1 - setMass nu S := by
  have hsum : setMass nu S + setMass nu Sᶜ = 1 := by
    unfold setMass
    rw [← Finset.sum_add_distrib, ← hnu.2]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ S <;> simp [hu]
  linarith

theorem neighbor_mass (G : SimpleGraph V) (nu : V → ℝ) (v : V) :
    setMass nu (neighborSites G v) = weightedDegree G nu v := by
  rfl

omit [Fintype V] in
theorem neighborhood_independent (G : SimpleGraph V) (hTF : TriangleFree G) (v : V) :
    IndependentSet G (neighborSites G v) := by
  intro a b ha hb hab
  change G.Adj v a at ha
  change G.Adj v b at hb
  exact hTF v a b ha hab (G.symm hb)

theorem energy_restricted_independent (G : SimpleGraph V) (w : V → ℝ)
    (S : Set V) (hS : IndependentSet G S) : energy G (restricted w S) = 0 := by
  have hsum : (∑ u, ∑ v, if G.Adj u v then
      restricted w S u * restricted w S v else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases huv : G.Adj u v
    · by_cases hu : u ∈ S
      · have hv : ¬ v ∈ S := fun hv => hS u v hu hv huv
        simp [huv, restricted, hu, hv]
      · simp [huv, restricted, hu]
    · simp [huv]
  unfold energy
  rw [hsum]
  norm_num

theorem interaction_eq_degree_sum (G : SimpleGraph V) (nu h : V → ℝ) :
    interaction G nu h = ∑ u, h u * weightedDegree G nu u := by
  have hleft : (∑ u, ∑ v, if G.Adj u v then h u * nu v else 0) =
      ∑ u, h u * weightedDegree G nu u := by
    apply Finset.sum_congr rfl
    intro u _
    simp [weightedDegree, Finset.mul_sum, mul_ite]
  have hswap : (∑ u, ∑ v, if G.Adj u v then nu u * h v else 0) =
      ∑ u, ∑ v, if G.Adj u v then h u * nu v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [G.adj_comm v u]
    split_ifs <;> ring
  have hpoint (u v : V) :
      (if G.Adj u v then nu u * h v + h u * nu v else 0) =
        (if G.Adj u v then nu u * h v else 0) +
        (if G.Adj u v then h u * nu v else 0) := by
    split_ifs <;> ring
  simp only [interaction, hpoint, Finset.sum_add_distrib, hswap, hleft]
  ring

theorem interaction_neighborhood (G : SimpleGraph V) (nu : V → ℝ) (v : V) :
    interaction G nu (restricted nu (neighborSites G v)) = neighborSecondDegree G nu v := by
  rw [interaction_eq_degree_sum]
  simp [restricted, neighborSites, neighborSecondDegree, ite_mul]

theorem neighborhood_removal_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (a : ℝ) (v : V) :
    energy G (fun u => nu u - a * restricted nu (neighborSites G v) u) =
      energy G nu - a * neighborSecondDegree G nu v := by
  have hz := energy_restricted_independent G nu (neighborSites G v)
    (neighborhood_independent G hTF v)
  have hf : (fun u => nu u - a * restricted nu (neighborSites G v) u) =
      fun u => nu u + (-a) * restricted nu (neighborSites G v) u := by
    funext u
    ring
  rw [hf, energy_affine, hz, interaction_neighborhood]
  ring

theorem neighborhood_complement_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (v : V) :
    energy G (restricted nu (neighborSites G v)ᶜ) = energy G nu - neighborSecondDegree G nu v := by
  have hf : restricted nu (neighborSites G v)ᶜ =
      fun u => nu u - 1 * restricted nu (neighborSites G v) u := by
    funext u
    by_cases hu : u ∈ neighborSites G v <;> simp [restricted, hu]
  rw [hf, neighborhood_removal_energy G hTF nu 1 v]
  ring

def lowPureProfile (G : SimpleGraph V) (nu : V → ℝ) (p : ℝ) (v : V) : V → ℝ :=
  fun u => (p / (1 - weightedDegree G nu v)) * restricted nu (neighborSites G v)ᶜ u

def highPureProfile (G : SimpleGraph V) (nu : V → ℝ) (p : ℝ) (v : V) : V → ℝ :=
  fun u => nu u - ((1 - p) / weightedDegree G nu v) * restricted nu (neighborSites G v) u

theorem lowPureProfile_feasible (G : SimpleGraph V) {nu : V → ℝ}
    (hnu : Normalized nu) (p : ℝ) (hp : 0 < p) (v : V)
    (hd : weightedDegree G nu v ≤ 1 - p) : PhysicalPortion nu p (lowPureProfile G nu p v) := by
  have hden : 0 < 1 - weightedDegree G nu v := by linarith
  have hc0 : 0 ≤ p / (1 - weightedDegree G nu v) := div_nonneg (le_of_lt hp) (le_of_lt hden)
  have hc1 : p / (1 - weightedDegree G nu v) ≤ 1 :=
    (div_le_iff₀ hden).mpr (by linarith)
  have hmass : (∑ u, restricted nu (neighborSites G v)ᶜ u) = 1 - weightedDegree G nu v := by
    change setMass nu (neighborSites G v)ᶜ = _
    rw [setMass_complement hnu, neighbor_mass]
  constructor
  · intro u
    by_cases hu : u ∈ (neighborSites G v)ᶜ
    · simp only [lowPureProfile, restricted, if_pos hu]
      constructor
      · exact mul_nonneg hc0 (hnu.1 u)
      · nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (hnu.1 u)]
    · simp only [lowPureProfile, restricted, if_neg hu, mul_zero]
      exact ⟨le_rfl, hnu.1 u⟩
  · simp only [lowPureProfile, ← Finset.mul_sum]
    rw [hmass]
    field_simp [ne_of_gt hden]

theorem highPureProfile_feasible (G : SimpleGraph V) {nu : V → ℝ}
    (hnu : Normalized nu) (p : ℝ) (hp : p < 1) (v : V)
    (hd : 1 - p ≤ weightedDegree G nu v) : PhysicalPortion nu p (highPureProfile G nu p v) := by
  have hq : 0 < 1 - p := by linarith
  have hden : 0 < weightedDegree G nu v := by linarith
  have hc0 : 0 ≤ (1 - p) / weightedDegree G nu v := div_nonneg (le_of_lt hq) (le_of_lt hden)
  have hc1 : (1 - p) / weightedDegree G nu v ≤ 1 :=
    (div_le_iff₀ hden).mpr (by linarith)
  constructor
  · intro u
    by_cases hu : u ∈ neighborSites G v
    · simp only [highPureProfile, restricted, if_pos hu]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (hnu.1 u)]
      · nlinarith [mul_nonneg hc0 (hnu.1 u)]
    · simpa only [highPureProfile, restricted, if_neg hu, mul_zero, sub_zero]
        using And.intro (hnu.1 u) (le_refl (nu u))
  · simp only [highPureProfile, Finset.sum_sub_distrib, ← Finset.mul_sum, hnu.2]
    have hm : (∑ u, restricted nu (neighborSites G v) u) = weightedDegree G nu v := by
      rfl
    rw [hm]
    field_simp [ne_of_gt hden]

theorem lowPureProfile_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (p : ℝ) (v : V) :
    energy G (lowPureProfile G nu p v) =
      (p / (1 - weightedDegree G nu v)) ^ 2 * (energy G nu - neighborSecondDegree G nu v) := by
  unfold lowPureProfile
  rw [energy_scale, neighborhood_complement_energy G hTF nu v]

theorem highPureProfile_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (p : ℝ) (v : V) :
    energy G (highPureProfile G nu p v) =
      energy G nu - ((1 - p) / weightedDegree G nu v) * neighborSecondDegree G nu v :=
  neighborhood_removal_energy G hTF nu ((1 - p) / weightedDegree G nu v) v

/-- Conditional pure low-degree bound. The uniform physical-portion hypothesis
is explicit and is not the pointwise conclusion being proved. -/
theorem pure_low_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp : 0 < p)
    (hLower : PortionLowerBound G nu p k) (v : V) (hd : weightedDegree G nu v ≤ 1 - p) :
    neighborSecondDegree G nu v ≤ energy G nu - k * (1 - weightedDegree G nu v) ^ 2 := by
  have h := hLower (lowPureProfile G nu p v) (lowPureProfile_feasible G hnu p hp v hd)
  rw [lowPureProfile_energy G hTF nu p v] at h
  have hden : 0 < 1 - weightedDegree G nu v := by linarith
  have hs : 0 < (1 - weightedDegree G nu v) ^ 2 := by positivity
  have hp2 : 0 < p ^ 2 := by positivity
  have hid : (p / (1 - weightedDegree G nu v)) ^ 2 *
      (energy G nu - neighborSecondDegree G nu v) =
      (p ^ 2 * (energy G nu - neighborSecondDegree G nu v)) /
        (1 - weightedDegree G nu v) ^ 2 := by
    rw [div_pow]
    ring
  rw [hid] at h
  have hscaled := (le_div_iff₀ hs).mp h
  have hscaled' : p ^ 2 * (k * (1 - weightedDegree G nu v) ^ 2) ≤
      p ^ 2 * (energy G nu - neighborSecondDegree G nu v) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hcancel := (mul_le_mul_left hp2).mp hscaled'
  linarith

theorem pure_high_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp : p < 1)
    (hLower : PortionLowerBound G nu p k) (v : V) (hd : 1 - p ≤ weightedDegree G nu v) :
    neighborSecondDegree G nu v ≤
      ((energy G nu - k * p ^ 2) / (1 - p)) * weightedDegree G nu v := by
  have h := hLower (highPureProfile G nu p v) (highPureProfile_feasible G hnu p hp v hd)
  rw [highPureProfile_energy G hTF nu p v] at h
  have hq : 0 < 1 - p := by linarith
  have hden : 0 < weightedDegree G nu v := by linarith
  have he : ((1 - p) / weightedDegree G nu v) * neighborSecondDegree G nu v ≤
      energy G nu - k * p ^ 2 := by linarith
  have hid : ((1 - p) / weightedDegree G nu v) * neighborSecondDegree G nu v =
      ((1 - p) * neighborSecondDegree G nu v) / weightedDegree G nu v := by ring
  rw [hid] at he
  have hs := (div_le_iff₀ hden).mp he
  have ht : neighborSecondDegree G nu v ≤
      ((energy G nu - k * p ^ 2) * weightedDegree G nu v) / (1 - p) :=
    (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hs)
  calc
    neighborSecondDegree G nu v ≤
        ((energy G nu - k * p ^ 2) * weightedDegree G nu v) / (1 - p) := ht
    _ = ((energy G nu - k * p ^ 2) / (1 - p)) * weightedDegree G nu v := by ring

end Erdos128
