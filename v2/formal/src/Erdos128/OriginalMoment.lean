import Erdos128.PureProfiles

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- The contradiction hypothesis on the original real physical halves. -/
def NoCheapHalf (G : SimpleGraph V) (w : V → ℝ) (T : ℝ) : Prop :=
  ∀ f, PhysicalHalf w f → T ≤ energy G f

theorem noCheapHalf_iff_not_hasCheapHalf (G : SimpleGraph V) (w : V → ℝ) (T : ℝ) :
    NoCheapHalf G w T ↔ ¬ HasCheapHalf G w T := by
  constructor
  · intro h
    rintro ⟨f, hf, he⟩
    exact (not_lt_of_ge (h f hf)) he
  · intro h f hf
    exact le_of_not_gt (fun he => h ⟨f, hf, he⟩)

theorem original_half_of_portion {w : V → ℝ}
    (hw : Normalized w) (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y)
    (f : V → ℝ) (hf : PhysicalPortion (normalizedOn w Y) (1 / (2 * setMass w Y)) f) :
    PhysicalHalf w (fun v => setMass w Y * f v) := by
  have hy0 : 0 < setMass w Y := by linarith
  constructor
  · intro v
    constructor
    · exact mul_nonneg (le_of_lt hy0) (hf.1 v).1
    · calc
        setMass w Y * f v ≤ setMass w Y * normalizedOn w Y v :=
          mul_le_mul_of_nonneg_left (hf.1 v).2 (le_of_lt hy0)
        _ = restricted w Y v := by
          unfold normalizedOn
          field_simp [ne_of_gt hy0]
        _ ≤ w v := by
          by_cases hv : v ∈ Y
          · simp [restricted, hv]
          · simpa [restricted, hv] using hw.1 v
  · rw [← Finset.mul_sum, hf.2]
    field_simp [ne_of_gt hy0]
    ring

/-- The density premise for the pure profiles is derived from the original
half obstruction by the actual lifting f -> y f. -/
theorem portion_lower_from_original (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y) :
    PortionLowerBound G (normalizedOn w Y) (1 / (2 * setMass w Y)) (4 * T) := by
  intro f hf
  have hy0 : 0 < setMass w Y := by linarith
  have hy2 : 0 < (setMass w Y) ^ 2 := by positivity
  have h := hNo (fun v => setMass w Y * f v) (original_half_of_portion hw Y hy f hf)
  rw [energy_scale] at h
  have he : T / (setMass w Y) ^ 2 ≤ energy G f :=
    (div_le_iff₀ hy2).mpr (by simpa only [mul_comm] using h)
  have hid : (4 * T) * (1 / (2 * setMass w Y)) ^ 2 = T / (setMass w Y) ^ 2 := by
    field_simp [ne_of_gt hy0]
    ring
  rw [hid]
  exact he

theorem weighted_degree_average (G : SimpleGraph V) (nu : V → ℝ) :
    (∑ v, nu v * weightedDegree G nu v) = 2 * energy G nu := by
  rw [← interaction_eq_degree_sum G nu nu]
  have hpoint (u v : V) :
      (if G.Adj u v then nu u * nu v + nu u * nu v else 0) =
      2 * (if G.Adj u v then nu u * nu v else 0) := by
    split_ifs <;> ring
  simp only [interaction, energy, hpoint, ← Finset.mul_sum]
  ring

/-- Finite Fubini identity for the actual second neighborhood field. -/
theorem weighted_second_moment_identity (G : SimpleGraph V) (nu : V → ℝ) :
    (∑ v, nu v * neighborSecondDegree G nu v) =
      ∑ v, nu v * (weightedDegree G nu v) ^ 2 := by
  let h : V → ℝ := fun v => nu v * weightedDegree G nu v
  have hsym : interaction G h nu = interaction G nu h := by
    unfold interaction
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hleft : (∑ v, nu v * neighborSecondDegree G nu v) = interaction G h nu := by
    rw [interaction_eq_degree_sum]
    rfl
  rw [hleft, hsym, interaction_eq_degree_sum]
  apply Finset.sum_congr rfl
  intro v _
  dsimp [h]
  ring

def profileSlack (mu p k d : ℝ) : ℝ :=
  let q := 1 - p
  let s := (mu - k * p ^ 2) / q
  let u := max (q - d) 0
  (s - 2 * k * p) * u - k * u ^ 2

theorem pure_pointwise_upper (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hLower : PortionLowerBound G nu p k) (v : V) :
    neighborSecondDegree G nu v ≤
      ((energy G nu - k * p ^ 2) / (1 - p)) * weightedDegree G nu v +
      profileSlack (energy G nu) p k (weightedDegree G nu v) := by
  have hq : 0 < 1 - p := by linarith
  by_cases hd : weightedDegree G nu v ≤ 1 - p
  · have h := pure_low_bound G hTF hnu p k hp0 hLower v hd
    have hm : max (1 - p - weightedDegree G nu v) 0 = 1 - p - weightedDegree G nu v :=
      max_eq_left (by linarith)
    have hid : ((energy G nu - k * p ^ 2) / (1 - p)) * weightedDegree G nu v +
        profileSlack (energy G nu) p k (weightedDegree G nu v) =
        energy G nu - k * (1 - weightedDegree G nu v) ^ 2 := by
      simp only [profileSlack, hm]
      field_simp [ne_of_gt hq]
      ring
    rw [hid]
    exact h
  · have hd' : 1 - p ≤ weightedDegree G nu v := le_of_lt (lt_of_not_ge hd)
    have h := pure_high_bound G hTF hnu p k hp1 hLower v hd'
    have hm : max (1 - p - weightedDegree G nu v) 0 = 0 := max_eq_right (by linarith)
    simpa [profileSlack, hm] using h

/-- The variance calculation is proved here from finite sums; its graph
instances below supply the mean and Fubini identities as proven results. -/
theorem variance_budget_of_moments (nu D E H : V → ℝ) (r s : ℝ)
    (hnu : Normalized nu) (hmean : ∑ v, nu v * D v = r)
    (hsecond : (∑ v, nu v * E v) = ∑ v, nu v * (D v) ^ 2)
    (hpoint : ∀ v, E v ≤ s * D v + H v) :
    0 ≤ r * (s - r) + ∑ v, nu v * (H v - (D v - r) ^ 2) := by
  have hsum := Finset.sum_le_sum
    (fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hpoint v) (hnu.1 v))
  have hright : (∑ v, nu v * (s * D v + H v)) = s * r + ∑ v, nu v * H v := by
    have hmove (v : V) : nu v * (s * D v) = s * (nu v * D v) := by ring
    simp only [mul_add, Finset.sum_add_distrib, hmove, ← Finset.mul_sum, hmean]
  rw [hsecond, hright] at hsum
  have hexpand (v : V) : nu v * (H v - (D v - r) ^ 2) =
      nu v * H v - nu v * (D v) ^ 2 + (2 * r) * (nu v * D v) - r ^ 2 * nu v := by
    ring
  have hbudget : r * (s - r) + (∑ v, nu v * (H v - (D v - r) ^ 2)) =
      s * r + (∑ v, nu v * H v) - ∑ v, nu v * (D v) ^ 2 := by
    simp only [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hmean, hnu.2]
    ring
  rw [hbudget]
  linarith

def M1Budget (G : SimpleGraph V) (nu : V → ℝ) (p k : ℝ) : ℝ :=
  let mu := energy G nu
  let r := 2 * mu
  let s := (mu - k * p ^ 2) / (1 - p)
  r * (s - r) + ∑ v, nu v *
    (profileSlack mu p k (weightedDegree G nu v) - (weightedDegree G nu v - r) ^ 2)

theorem integrated_M1 (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu : V → ℝ} (hnu : Normalized nu) (p k : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hLower : PortionLowerBound G nu p k) :
    0 ≤ M1Budget G nu p k := by
  unfold M1Budget
  exact variance_budget_of_moments nu (weightedDegree G nu) (neighborSecondDegree G nu)
    (fun v => profileSlack (energy G nu) p k (weightedDegree G nu v))
    (2 * energy G nu) ((energy G nu - k * p ^ 2) / (1 - p)) hnu
    (weighted_degree_average G nu) (weighted_second_moment_identity G nu)
    (pure_pointwise_upper G hTF hnu p k hp0 hp1 hLower)

/-- The integrated M1 inequality is a proved necessary consequence of the
original half obstruction, rather than a moment supplied as an assumption. -/
theorem original_M1 (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hNo : NoCheapHalf G w T)
    (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y) :
    0 ≤ M1Budget G (normalizedOn w Y) (1 / (2 * setMass w Y)) (4 * T) := by
  have hy0 : 0 < setMass w Y := by linarith
  have hden : 0 < 2 * setMass w Y := by positivity
  have hp0 : 0 < (1 : ℝ) / (2 * setMass w Y) := one_div_pos.mpr hden
  have hp1 : (1 : ℝ) / (2 * setMass w Y) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  exact integrated_M1 G hTF (normalizedOn_normalized w hw.1 Y hy0)
    (1 / (2 * setMass w Y)) (4 * T) hp0 hp1
    (portion_lower_from_original G hw T hNo Y hy)

end Erdos128
