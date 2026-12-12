import Erdos128.DeletedCutCompletion
import Erdos128.OuterReduction
import Erdos128.BoundaryGuard

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

theorem original_side_energy_lower (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (T : ℝ) (hNo : NoCheapHalf G w T) (Y : Set V) (hy : (1 : ℝ) / 2 ≤ setMass w Y) :
    4 * T * (setMass w Y) ^ 2 ≤ energy G (restricted w Y) := by
  obtain ⟨f, hf, he⟩ := proportional_set_half G hw Y hy
  have hy0 : 0 < setMass w Y := by linarith
  have hden : 0 < 4 * (setMass w Y) ^ 2 := by positivity
  have h := hNo f hf
  rw [he] at h
  have hs := (le_div_iff₀ hden).mp h
  nlinarith only [hs]

theorem original_side_energy_upper (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T I : ℝ) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : (1 : ℝ) / 3 ≤ setMass w X) (hi : cutInternalEnergy G w X ≤ I) :
    energy G (restricted w Xᶜ) ≤ min I (I + completionPsi (setMass w X) - T) := by
  have ha : 0 ≤ energy G (restricted w X) := energy_nonneg G (by
    intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, hw.1 v])
  have hc := obstruction_completion_bound G hTF hw T hNo X hx
  unfold cutInternalEnergy at hi
  exact le_min (by linarith) (by linarith)

theorem regional_mu_ceiling (x mu : ℝ) (hx : (1 : ℝ) / 3 ≤ x) (hxh : x ≤ 1 / 2)
    (hmu : 0 ≤ mu) (h1 : mu * (1 - x) ^ 2 ≤ (401 : ℝ) / 10000)
    (h2 : mu * (1 - x) ^ 2 ≤ (401 : ℝ) / 10000 + completionPsi x - 3 / 125) :
    mu < (203 : ℝ) / 2000 := by
  have hy : 0 < 1 - x := by linarith
  by_cases hc : x ≤ (371 : ℝ) / 1000
  · have hs : (1 - (371 : ℝ) / 1000) ^ 2 ≤ (1 - x) ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ 371 / 1000 - x by linarith)
        (show 0 ≤ 2 - 371 / 1000 - x by linarith)
      nlinarith only [hp]
    have hm := le_trans (mul_le_mul_of_nonneg_left hs hmu) h1
    nlinarith only [hm]
  · have hc' : (371 : ℝ) / 1000 ≤ x := le_of_lt (lt_of_not_ge hc)
    have hgap : (401 : ℝ) / 10000 + completionPsi x - 3 / 125 <
        (203 : ℝ) / 2000 * (1 - x) ^ 2 := by
      by_cases hb : x ≤ (3 : ℝ) / 8
      · simp only [completionPsi, if_pos hb]
        have hid : (203 : ℝ) / 2000 * (1 - x) ^ 2 - 401 / 10000 + 3 / 125 -
            (3 * x ^ 2 / 2 - 5 * x / 4 + 9 / 32) =
            192123 / 2000000000 + (3719 / 1000000) * (x - 371 / 1000) +
              (2797 / 2000) * (x - 371 / 1000) * (3 / 8 - x) := by ring
        have hp := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hb)
        have hl := sub_nonneg.mpr hc'
        nlinarith only [hid, hp, hl]
      · simp only [completionPsi, if_neg hb, if_pos hxh]
        have hid : (203 : ℝ) / 2000 * (1 - x) ^ 2 - 401 / 10000 + 3 / 125 -
            x * (1 / 2 - x) / 2 = (1203 / 2000) * (x - 151 / 401) ^ 2 + 439 / 4010000 := by ring
        nlinarith only [hid, sq_nonneg (x - 151 / 401)]
    exact (mul_lt_mul_right (sq_pos_of_pos hy)).mp (lt_of_le_of_lt h2 hgap)

theorem regional_cubic_bound (x : ℝ) (hx : (1 : ℝ) / 3 ≤ x) (hxh : x ≤ 1 / 2) :
    x * (1 / 25 + completionPsi x) ≤ (3 : ℝ) / 125 := by
  by_cases hb : x ≤ (3 : ℝ) / 8
  · simp only [completionPsi, if_pos hb]
    have hid : (3 : ℝ) / 125 - x * (1 / 25 + (3 * x ^ 2 / 2 - 5 * x / 4 + 9 / 32)) =
        27 / 128000 + (3 / 3200) * (3 / 8 - x) +
          (x - 1 / 3) * (3 / 8 - x) * (3 * x / 2 - 3 / 16) := by ring
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb))
      (show 0 ≤ 3 * x / 2 - 3 / 16 by linarith)
    have hl := sub_nonneg.mpr hb
    nlinarith only [hid, hp, hl]
  · simp only [completionPsi, if_neg hb, if_pos hxh]
    have hid : (3 : ℝ) / 125 - x * (1 / 25 + x * (1 / 2 - x) / 2) =
        (x - 2 / 5) ^ 2 * (x / 2 + 3 / 20) := by ring
    have hp := mul_nonneg (sq_nonneg (x - 2 / 5)) (show 0 ≤ x / 2 + 3 / 20 by linarith)
    linarith

theorem pure_low_parabola_bound (mu k d : ℝ) (hk : 0 ≤ k) :
    mu - k * (1 - d) ^ 2 - d ^ 2 + 2 * mu * d ≤
      mu - k + (k + mu) ^ 2 / (1 + k) := by
  have hden : 0 < 1 + k := by linarith
  have hid : (mu - k + (k + mu) ^ 2 / (1 + k)) -
      (mu - k * (1 - d) ^ 2 - d ^ 2 + 2 * mu * d) =
      ((1 + k) * d - (k + mu)) ^ 2 / (1 + k) := by
    field_simp [ne_of_gt hden]
    ring
  have hn := div_nonneg (sq_nonneg ((1 + k) * d - (k + mu))) hden.le
  linarith

theorem physical_pure_maximum (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 0 ≤ k) (hLower : PortionLowerBound G nu p k) :
    (2 * energy G nu) ^ 2 ≤ max
      (energy G nu - k + (k + energy G nu) ^ 2 / (1 + k))
      ((((energy G nu - k * p ^ 2) / (1 - p)) + 2 * energy G nu) ^ 2 / 4) := by
  let mu := energy G nu
  let s := (mu - k * p ^ 2) / (1 - p)
  let M := max (mu - k + (k + mu) ^ 2 / (1 + k)) ((s + 2 * mu) ^ 2 / 4)
  have hp (v : V) : neighborSecondDegree G nu v - (weightedDegree G nu v) ^ 2 +
      (2 * mu) * weightedDegree G nu v ≤ M := by
    by_cases hd : weightedDegree G nu v ≤ 1 - p
    · have h := pure_low_bound G hTF hnu p k hp0 hLower v hd
      have hq := pure_low_parabola_bound mu k (weightedDegree G nu v) hk
      apply le_trans (show _ ≤ mu - k + (k + mu) ^ 2 / (1 + k) by dsimp [mu] at *; linarith)
      exact le_max_left _ _
    · have h := pure_high_bound G hTF hnu p k hp1 hLower v (le_of_lt (lt_of_not_ge hd))
      apply le_trans (show _ ≤ (s + 2 * mu) ^ 2 / 4 by
        dsimp [s, mu] at *
        nlinarith [sq_nonneg (weightedDegree G nu v -
          (((energy G nu - k * p ^ 2) / (1 - p)) + 2 * energy G nu) / 2)])
      exact le_max_right _ _
  have hs := lawMean_le_on_support hnu
    (fun v => neighborSecondDegree G nu v - (weightedDegree G nu v) ^ 2 + (2 * mu) * weightedDegree G nu v)
    M (fun v _ => hp v)
  have he : lawMean nu (fun v => neighborSecondDegree G nu v - (weightedDegree G nu v) ^ 2 +
      (2 * mu) * weightedDegree G nu v) = (2 * mu) ^ 2 := by
    simp only [lawMean_add, lawMean_sub, lawMean_smul]
    change (∑ v, nu v * neighborSecondDegree G nu v) -
      (∑ v, nu v * (weightedDegree G nu v) ^ 2) +
      (2 * mu) * (∑ v, nu v * weightedDegree G nu v) = (2 * mu) ^ 2
    rw [weighted_second_moment_identity, weighted_degree_average]
    dsimp [mu]
    ring
  rwa [he] at hs

theorem pure_guard_sigma (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 0 ≤ k) (hLower : PortionLowerBound G nu p k)
    (hmu : k ≤ energy G nu) (hguard : pureGuard (energy G nu) k < 0) :
    2 * energy G nu ≤ (energy G nu - k * p ^ 2) / (1 - p) := by
  have hmax := physical_pure_maximum G hTF hnu p k hp0 hp1 hk hLower
  have hA1 : energy G nu - k + (k + energy G nu) ^ 2 / (1 + k) < (2 * energy G nu) ^ 2 := by
    unfold pureGuard at hguard
    nlinarith only [hguard]
  have hA2 : (2 * energy G nu) ^ 2 ≤
      ((((energy G nu - k * p ^ 2) / (1 - p)) + 2 * energy G nu) ^ 2 / 4) := by
    by_contra hn
    have ht : max (energy G nu - k + (k + energy G nu) ^ 2 / (1 + k))
        ((((energy G nu - k * p ^ 2) / (1 - p)) + 2 * energy G nu) ^ 2 / 4) <
          (2 * energy G nu) ^ 2 := max_lt hA1 (lt_of_not_ge hn)
    linarith
  have hq : 0 < 1 - p := by linarith
  have hnum : 0 ≤ energy G nu - k * p ^ 2 := by
    have hp := mul_nonneg hk (show 0 ≤ 1 - p ^ 2 by nlinarith [sq_nonneg (1 - p)])
    nlinarith only [hp, hmu]
  have hs := div_nonneg hnum hq.le
  have hm : 0 ≤ energy G nu := le_trans hk hmu
  by_contra hn
  have hprod := mul_pos
    (show 0 < 2 * energy G nu - ((energy G nu - k * p ^ 2) / (1 - p)) by linarith)
    (show 0 < 6 * energy G nu + ((energy G nu - k * p ^ 2) / (1 - p)) by linarith)
  nlinarith only [hprod, hA2]

theorem pure_sigma_energy_relation (j y T : ℝ) (hy : (1 : ℝ) / 2 < y)
    (hs : 2 * (j / y ^ 2) ≤
      ((j / y ^ 2) - (4 * T) * (1 / (2 * y)) ^ 2) / (1 - 1 / (2 * y))) :
    T * y ≤ j * (1 - y) := by
  have hy0 : 0 < y := by linarith
  have hp : (1 : ℝ) / (2 * y) < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * y)).mpr (by linarith)
  have hq : 0 < 1 - (1 : ℝ) / (2 * y) := by linarith
  have h := (le_div_iff₀ hq).mp hs
  have hn : 0 ≤ ((j / y ^ 2) - (4 * T) * (1 / (2 * y)) ^ 2) -
      2 * (j / y ^ 2) * (1 - 1 / (2 * y)) := sub_nonneg.mpr h
  have hm := mul_nonneg hn (pow_nonneg hy0.le 3)
  have hid : (((j / y ^ 2) - (4 * T) * (1 / (2 * y)) ^ 2) -
      2 * (j / y ^ 2) * (1 - 1 / (2 * y))) * y ^ 3 = j * (1 - y) - T * y := by
    field_simp [ne_of_gt hy0]
    ring
  rw [hid] at hm
  linarith

theorem regional_small_side_half (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (X : Set V) (hx : setMass w X ≤ (1 : ℝ) / 3)
    (hi : cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    ∃ f, PhysicalHalf w f ∧ energy G f < (3 : ℝ) / 125 := by
  have hy : (2 : ℝ) / 3 ≤ setMass w Xᶜ := by rw [setMass_complement hw X]; linarith
  have hXnn := energy_nonneg G (f := restricted w X) (by
    intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, hw.1 v])
  have hj : energy G (restricted w Xᶜ) ≤ (1 : ℝ) / 25 := by
    unfold cutInternalEnergy at hi
    linarith
  obtain ⟨f, hf, he⟩ := proportional_set_half G hw Xᶜ (by linarith)
  have hden : 0 < 4 * (setMass w Xᶜ) ^ 2 := by positivity
  have hc : energy G f ≤ (9 : ℝ) / 400 := by
    rw [he]
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg (setMass w Xᶜ - 2 / 3)]
  exact ⟨f, hf, lt_of_le_of_lt hc (by norm_num)⟩

theorem regional_balanced_half (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (X : Set V) (hx : setMass w X = (1 : ℝ) / 2)
    (hi : cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    ∃ f, PhysicalHalf w f ∧ energy G f < (3 : ℝ) / 125 := by
  have hy : setMass w Xᶜ = (1 : ℝ) / 2 := by rw [setMass_complement hw X, hx]; norm_num
  unfold cutInternalEnergy at hi
  rcases le_total (energy G (restricted w X)) (energy G (restricted w Xᶜ)) with h | h
  · exact ⟨restricted w X, restricted_physical_half hw X hx, by nlinarith only [hi, h]⟩
  · exact ⟨restricted w Xᶜ, restricted_physical_half hw Xᶜ hy, by nlinarith only [hi, h]⟩

theorem regional_obstruction_cross_energy (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (hNo : NoCheapHalf G w ((3 : ℝ) / 125))
    (X : Set V) (hx : (1 : ℝ) / 3 < setMass w X) (hxh : setMass w X < 1 / 2)
    (hi : cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    ((3 : ℝ) / 125) * setMass w Xᶜ ≤ energy G (restricted w Xᶜ) * setMass w X := by
  let x := setMass w X
  let y := setMass w Xᶜ
  let j := energy G (restricted w Xᶜ)
  let mu := energy G (normalizedOn w Xᶜ)
  let p := (1 : ℝ) / (2 * y)
  let k := 4 * ((3 : ℝ) / 125)
  have hxy : y = 1 - x := setMass_complement hw X
  have hy : (1 : ℝ) / 2 < y := by dsimp [y, x] at *; linarith
  have hy0 : 0 < y := by linarith
  have hnu := normalizedOn_normalized w hw.1 Xᶜ hy0
  have hmuNN : 0 ≤ mu := energy_nonneg G hnu.1
  have hmuEq : mu = j / y ^ 2 := energy_normalizedOn G w Xᶜ hy0
  have hscale : mu * y ^ 2 = j := by
    rw [hmuEq]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hy0))
  have hRest := obstruction_completion_bound G hTF hw ((3 : ℝ) / 125) hNo X hx.le
  have hXnn := energy_nonneg G (f := restricted w X) (by
    intro v
    by_cases hv : v ∈ X <;> simp [restricted, hv, hw.1 v])
  have hJ1 : j ≤ (401 : ℝ) / 10000 := by unfold cutInternalEnergy at hi; dsimp [j]; linarith
  have hJ2 : j ≤ (401 : ℝ) / 10000 + completionPsi x - 3 / 125 := by
    unfold cutInternalEnergy at hi
    dsimp [j, x]
    linarith
  have hceil := regional_mu_ceiling x mu hx.le hxh.le hmuNN
    (by rw [← hxy, hscale]; exact hJ1) (by rw [← hxy, hscale]; exact hJ2)
  have hp0 : 0 < p := one_div_pos.mpr (by dsimp [y]; positivity)
  have hp1 : p < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * y)).mpr (by linarith)
  have hLower : PortionLowerBound G (normalizedOn w Xᶜ) p k :=
    portion_lower_from_original G hw ((3 : ℝ) / 125) hNo Xᶜ hy
  have hmulower : k ≤ mu := original_normalized_energy_lower G hw ((3 : ℝ) / 125) hNo Xᶜ hy
  have hguard := pureGuard_negative mu k hceil.le (by dsimp [k]; norm_num)
  have hs := pure_guard_sigma G hTF hnu p k hp0 hp1 (by dsimp [k]; norm_num) hLower hmulower hguard
  have hsj : 2 * (j / y ^ 2) ≤
      ((j / y ^ 2) - (4 * ((3 : ℝ) / 125)) * (1 / (2 * y)) ^ 2) / (1 - 1 / (2 * y)) := by
    change 2 * mu ≤ (mu - k * p ^ 2) / (1 - p) at hs
    simpa only [hmuEq, p, k] using hs
  have hr := pure_sigma_energy_relation j y ((3 : ℝ) / 125) hy hsj
  have hyx : 1 - y = x := by linarith only [hxy]
  simpa only [hyx] using hr

/-- The regional conclusion is weak, so equality at x=2/5 is retained. -/
theorem low_internal_cut_half (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (X : Set V)
    (horder : setMass w X ≤ setMass w Xᶜ) (hi : cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ (3 : ℝ) / 125 := by
  by_contra hn
  have hStrict : ∀ f, PhysicalHalf w f → (3 : ℝ) / 125 < energy G f := by
    intro f hf
    exact lt_of_not_ge (fun he => hn ⟨f, hf, he⟩)
  have hNo : NoCheapHalf G w ((3 : ℝ) / 125) := fun f hf => (hStrict f hf).le
  have hx : (1 : ℝ) / 3 < setMass w X := by
    by_contra hx
    obtain ⟨f, hf, he⟩ := regional_small_side_half G hw X (le_of_not_gt hx) hi
    have hh := hNo f hf
    linarith
  have hhalf : setMass w X ≤ (1 : ℝ) / 2 := by
    rw [setMass_complement hw X] at horder
    linarith
  have hxh : setMass w X < (1 : ℝ) / 2 := by
    rcases lt_or_eq_of_le hhalf with h | h
    · exact h
    · obtain ⟨f, hf, he⟩ := regional_balanced_half G hw X h hi
      have hh := hNo f hf
      linarith
  have hCross := regional_obstruction_cross_energy G hTF hw hNo X hx hxh hi
  have hRest := strict_obstruction_completion_bound G hTF hw ((3 : ℝ) / 125) hStrict X hx.le
  have hx0 : 0 < setMass w X := by linarith
  have hProd := mul_lt_mul_of_pos_left hRest hx0
  have hY := setMass_complement hw X
  have hstrict : (3 : ℝ) / 125 < setMass w X * (cutInternalEnergy G w X + completionPsi (setMass w X)) := by
    unfold cutInternalEnergy
    nlinarith only [hProd, hCross, hY]
  have hbound : setMass w X * (cutInternalEnergy G w X + completionPsi (setMass w X)) ≤ (3 : ℝ) / 125 :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hi (completionPsi (setMass w X))) hx0.le)
      (regional_cubic_bound (setMass w X) hx.le hxh.le)
  linarith

/-- The low-cut conclusion is independent of the orientation of the cut. -/
theorem low_internal_cut_half_any (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (X : Set V)
    (hi : cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    ∃ f, PhysicalHalf w f ∧ energy G f ≤ (3 : ℝ) / 125 := by
  rcases le_total (setMass w X) (setMass w Xᶜ) with h | h
  · exact low_internal_cut_half G hTF hw X h hi
  · apply low_internal_cut_half G hTF hw Xᶜ
    · simpa only [compl_compl] using h
    · simpa only [cutInternalEnergy_complement] using hi

/-- A strict obstruction above 3/125 forces every internal cut above 1/25. -/
theorem obstructed_cut_floor (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hT : (3 : ℝ) / 125 < T)
    (hNo : NoCheapHalf G w T) (X : Set V) :
    (1 : ℝ) / 25 < cutInternalEnergy G w X := by
  by_contra hn
  obtain ⟨f, hf, he⟩ := low_internal_cut_half_any G hTF hw X (le_of_not_gt hn)
  have hh := hNo f hf
  linarith

/-- This interface consumes, rather than proves, the external high-density cut result. -/
theorem energy_ceiling_of_high_cut_implication (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hT : (3 : ℝ) / 125 < T)
    (hNo : NoCheapHalf G w T)
    (hHighCut : (3197 : ℝ) / 10000 < 2 * energy G w →
      ∃ X : Set V, cutInternalEnergy G w X ≤ (1 : ℝ) / 25) :
    energy G w ≤ (3197 : ℝ) / 20000 := by
  by_contra hn
  obtain ⟨X, hX⟩ := hHighCut (by linarith)
  have hf := obstructed_cut_floor G hTF hw T hT hNo X
  linarith

/-- The cap is deduced from independent completion over the original real capacities. -/
theorem original_independent_mass_cap (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (hNo : NoCheapHalf G w ((49 : ℝ) / 2000))
    (A : Set V) (hA : IndependentSet G A) : setMass w A < (3673 : ℝ) / 10000 := by
  by_contra hn
  obtain ⟨f, hf, he⟩ := independent_completion G hTF hw ((3673 : ℝ) / 10000)
    (by norm_num) A hA (le_of_not_gt hn)
  have hh := hNo f hf
  norm_num [completionPsi] at he
  linarith

def OriginalOuterDomain (G : SimpleGraph V) (w : V → ℝ) (X : Set V) : Prop :=
  (1 : ℝ) / 3 < setMass w X ∧ setMass w X < (23 : ℝ) / 50 ∧
    (1 : ℝ) / 25 < cutInternalEnergy G w X ∧ cutInternalEnergy G w X ≤ (2 : ℝ) / 47 ∧
    4 * ((49 : ℝ) / 2000) * (setMass w Xᶜ) ^ 2 ≤ energy G (restricted w Xᶜ) ∧
    energy G (restricted w Xᶜ) ≤ min ((2 : ℝ) / 47)
      ((2 : ℝ) / 47 + completionPsi (setMass w X) - 49 / 2000) ∧
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ energy G (restricted w Xᶜ) =
      (1 - z) * (4 * ((49 : ℝ) / 2000) * (setMass w Xᶜ) ^ 2) +
        z * min ((2 : ℝ) / 47) ((2 : ℝ) / 47 + completionPsi (setMass w X) - 49 / 2000)

theorem original_outer_domain (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (hNo : NoCheapHalf G w ((49 : ℝ) / 2000))
    (X : Set V) (horder : setMass w X ≤ setMass w Xᶜ)
    (hi : cutInternalEnergy G w X ≤ (2 : ℝ) / 47) : OriginalOuterDomain G w X := by
  have hx := obstructed_cut_mass_gt_third G hw hNo X hi
  have hxh := obstructed_cut_mass_lt_half G hw hNo X horder hi
  have hy : (1 : ℝ) / 2 < setMass w Xᶜ := by rw [setMass_complement hw X]; linarith
  have hjl := original_side_energy_lower G hw ((49 : ℝ) / 2000) hNo Xᶜ hy.le
  have hju := original_side_energy_upper G hTF hw ((49 : ℝ) / 2000) ((2 : ℝ) / 47) hNo X hx.le hi
  have hil : (1 : ℝ) / 25 < cutInternalEnergy G w X := by
    by_contra hn
    obtain ⟨f, hf, he⟩ := low_internal_cut_half G hTF hw X horder (le_of_not_gt hn)
    have hh := hNo f hf
    linarith
  have hxu : setMass w X < (23 : ℝ) / 50 := by
    by_contra hn
    have hg := upper_cut_mass_gap_positive (setMass w X) (le_of_not_gt hn) hxh.le
    have hY := setMass_complement hw X
    rw [← hY] at hg
    have hright := le_trans hju (min_le_right _ _)
    nlinarith only [hg, hright, hjl]
  refine ⟨hx, hxu, hil, hi, hjl, hju, ?_⟩
  exact energy_interval_coordinate _ _ _ hjl hju

end Erdos128

#print axioms Erdos128.original_side_energy_lower
#print axioms Erdos128.original_side_energy_upper
#print axioms Erdos128.regional_mu_ceiling
#print axioms Erdos128.regional_cubic_bound
#print axioms Erdos128.physical_pure_maximum
#print axioms Erdos128.pure_guard_sigma
#print axioms Erdos128.pure_sigma_energy_relation
#print axioms Erdos128.regional_obstruction_cross_energy
#print axioms Erdos128.low_internal_cut_half
#print axioms Erdos128.original_outer_domain

#print axioms Erdos128.low_internal_cut_half_any
#print axioms Erdos128.obstructed_cut_floor
#print axioms Erdos128.energy_ceiling_of_high_cut_implication
#print axioms Erdos128.original_independent_mass_cap
