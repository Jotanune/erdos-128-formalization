import Erdos128.IndependentCompletion
import Erdos128.DegreeLaw
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def originalEdgeDensity (G : SimpleGraph V) (w : V → ℝ) : ℝ := 2 * energy G w

def originalDegreeVariance (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  lawMean w (fun v => (weightedDegree G w v - originalEdgeDensity G w) ^ 2)

def orientedEdgeLaw (G : SimpleGraph V) (w : V → ℝ) : V × V → ℝ :=
  fun z => if G.Adj z.1 z.2 then w z.1 * w z.2 / originalEdgeDensity G w else 0

theorem orientedEdgeLaw_normalized (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hr : 0 < originalEdgeDensity G w) :
    Normalized (orientedEdgeLaw G w) := by
  classical
  constructor
  · intro z
    unfold orientedEdgeLaw
    split_ifs
    · exact div_nonneg (mul_nonneg (hw _) (hw _)) hr.le
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have hp (a b : V) : orientedEdgeLaw G w (a,b) =
        (if G.Adj a b then w a * w b else 0) / originalEdgeDensity G w := by
      unfold orientedEdgeLaw
      split_ifs <;> simp
    simp_rw [hp]
    simp_rw [← Finset.sum_div]
    have hsum : (∑ a, ∑ b, if G.Adj a b then w a * w b else 0) =
        originalEdgeDensity G w := by unfold originalEdgeDensity energy; ring
    rw [hsum, div_self (ne_of_gt hr)]

theorem orientedEdgeLaw_first_mean (G : SimpleGraph V) (w F : V → ℝ) :
    lawMean (orientedEdgeLaw G w) (fun z => F z.1) =
      lawMean w (fun v => weightedDegree G w v * F v) / originalEdgeDensity G w := by
  classical
  unfold lawMean
  rw [Fintype.sum_prod_type]
  have hp (a b : V) : orientedEdgeLaw G w (a,b) * F a =
      (w a * F a) * (if G.Adj a b then w b else 0) / originalEdgeDensity G w := by
    unfold orientedEdgeLaw
    split_ifs <;> ring
  simp_rw [hp, ← Finset.sum_div, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  unfold weightedDegree
  ring

theorem orientedEdgeLaw_swap_mean (G : SimpleGraph V) (w : V → ℝ) (F : V × V → ℝ) :
    lawMean (orientedEdgeLaw G w) (fun z => F (z.2,z.1)) =
      lawMean (orientedEdgeLaw G w) F := by
  classical
  unfold lawMean
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hs : orientedEdgeLaw G w (b,a) = orientedEdgeLaw G w (a,b) := by
    unfold orientedEdgeLaw
    rw [G.adj_comm b a]
    split_ifs <;> ring
  rw [hs]

theorem orientedEdgeLaw_endpoint_degree_mean (G : SimpleGraph V) (w : V → ℝ) :
    lawMean (orientedEdgeLaw G w)
      (fun z => weightedDegree G w z.1 + weightedDegree G w z.2) =
      2 * lawMean w (fun v => weightedDegree G w v ^ 2) / originalEdgeDensity G w := by
  rw [lawMean_add]
  have hr : lawMean (orientedEdgeLaw G w) (fun z => weightedDegree G w z.2) =
      lawMean (orientedEdgeLaw G w) (fun z => weightedDegree G w z.1) :=
    orientedEdgeLaw_swap_mean G w (fun z => weightedDegree G w z.1)
  rw [hr, orientedEdgeLaw_first_mean]
  have hp : (fun v => weightedDegree G w v * weightedDegree G w v) =
      fun v => weightedDegree G w v ^ 2 := by funext v; ring
  rw [hp]
  ring

theorem originalDegreeVariance_nonnegative (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) : 0 ≤ originalDegreeVariance G w :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (hw v) (sq_nonneg _))

theorem originalDegreeVariance_identity (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) : originalDegreeVariance G w =
      lawMean w (fun v => weightedDegree G w v ^ 2) - originalEdgeDensity G w ^ 2 := by
  have hp : (fun v => (weightedDegree G w v - originalEdgeDensity G w) ^ 2) =
      fun v => weightedDegree G w v ^ 2 -
        (2 * originalEdgeDensity G w) * weightedDegree G w v + originalEdgeDensity G w ^ 2 := by
    funext v
    ring
  unfold originalDegreeVariance
  rw [hp, lawMean_add, lawMean_sub, lawMean_smul, lawMean_const hw]
  have hm : lawMean w (weightedDegree G w) = originalEdgeDensity G w :=
    weighted_degree_average G w
  rw [hm]
  ring

def edgeAtom (a b : V) : V → ℝ :=
  fun v => singleMass a (1 / 2) v + singleMass b (1 / 2) v

theorem edgeAtom_normalized (a b : V) : Normalized (edgeAtom a b) := by
  classical
  constructor
  · intro v
    unfold edgeAtom singleMass
    split_ifs <;> norm_num
  · norm_num [edgeAtom, singleMass, Finset.sum_add_distrib]

theorem weightedDegree_singleMass (G : SimpleGraph V) (a : V) (c : ℝ) (v : V) :
    weightedDegree G (singleMass a c) v = if G.Adj v a then c else 0 := by
  classical
  unfold weightedDegree
  rw [Finset.sum_eq_single a]
  · simp [singleMass]
  · intro b _ hba
    simp [singleMass, hba]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

theorem interaction_edgeAtom (G : SimpleGraph V) (f : V → ℝ) (a b : V) :
    interaction G f (edgeAtom a b) =
      (weightedDegree G f a + weightedDegree G f b) / 2 := by
  have h : interaction G f (edgeAtom a b) =
      interaction G f (singleMass a (1 / 2)) + interaction G f (singleMass b (1 / 2)) := by
    simp only [interaction_eq_degree_sum, edgeAtom, add_mul, Finset.sum_add_distrib]
  rw [h, interaction_singleMass, interaction_singleMass]
  ring

theorem edgeAtom_energy (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    energy G (edgeAtom a b) = (1 : ℝ) / 4 := by
  have h := energy_affine G (singleMass a (1 / 2)) (singleMass b (1 / 2)) 1
  have he : (fun v => singleMass a (1 / 2) v + (1 : ℝ) * singleMass b (1 / 2) v) =
      edgeAtom a b := by funext v; simp [edgeAtom]
  rw [he, singleMass_energy, singleMass_energy, interaction_singleMass,
    weightedDegree_singleMass, if_pos (G.symm hab)] at h
  norm_num at h ⊢
  exact h

def edgeReweight (w : V → ℝ) (t : ℝ) (a b : V) : V → ℝ :=
  fun v => (1 - t) * w v + t * edgeAtom a b v

theorem edgeReweight_normalized {w : V → ℝ} (hw : Normalized w)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : V) :
    Normalized (edgeReweight w t a b) := by
  constructor
  · intro v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw.1 v))
      (mul_nonneg ht0 ((edgeAtom_normalized a b).1 v))
  · simp only [edgeReweight, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw.2, (edgeAtom_normalized a b).2]
    ring

theorem weightedDegree_scale (G : SimpleGraph V) (w : V → ℝ) (c : ℝ) (v : V) :
    weightedDegree G (fun u => c * w u) v = c * weightedDegree G w v := by
  classical
  simp [weightedDegree, Finset.mul_sum, mul_ite]

theorem edgeReweight_density (G : SimpleGraph V) (w : V → ℝ) (t : ℝ)
    {a b : V} (hab : G.Adj a b) :
    originalEdgeDensity G (edgeReweight w t a b) =
      (1 - t) ^ 2 * originalEdgeDensity G w + t * (1 - t) *
        (weightedDegree G w a + weightedDegree G w b) + t ^ 2 / 2 := by
  unfold originalEdgeDensity edgeReweight
  rw [energy_affine, energy_scale, interaction_edgeAtom, weightedDegree_scale,
    weightedDegree_scale, edgeAtom_energy G hab]
  ring

theorem orientedEdgeLaw_congr_on_edges (G : SimpleGraph V) (w : V → ℝ)
    (F H : V × V → ℝ) (h : ∀ a b, G.Adj a b → F (a,b) = H (a,b)) :
    lawMean (orientedEdgeLaw G w) F = lawMean (orientedEdgeLaw G w) H := by
  classical
  unfold lawMean
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : G.Adj z.1 z.2
  · rw [h _ _ hz]
  · simp [orientedEdgeLaw, hz]

theorem mean_edgeReweight_density (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hr : 0 < originalEdgeDensity G w) (t : ℝ) :
    lawMean (orientedEdgeLaw G w) (fun z => originalEdgeDensity G (edgeReweight w t z.1 z.2)) =
      (1 - t) ^ 2 * originalEdgeDensity G w +
      t * (1 - t) * (2 * lawMean w (fun v => weightedDegree G w v ^ 2) /
        originalEdgeDensity G w) + t ^ 2 / 2 := by
  have he := orientedEdgeLaw_congr_on_edges G w
    (fun z => originalEdgeDensity G (edgeReweight w t z.1 z.2))
    (fun z => (1 - t) ^ 2 * originalEdgeDensity G w +
      t * (1 - t) * (weightedDegree G w z.1 + weightedDegree G w z.2) + t ^ 2 / 2)
    (fun a b hab => edgeReweight_density G w t hab)
  rw [he]
  simp only [lawMean_add, lawMean_const (orientedEdgeLaw_normalized G hw hr),
    lawMean_smul, orientedEdgeLaw_endpoint_degree_mean]
  have hm := orientedEdgeLaw_endpoint_degree_mean G w
  rw [lawMean_add] at hm
  rw [hm]

theorem edge_variance_interpolation (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (hr : 0 < originalEdgeDensity G w)
    (t R : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hcap : ∀ a b, G.Adj a b → originalEdgeDensity G (edgeReweight w t a b) ≤ R) :
    energy G w ≤ (R - t ^ 2 / 2) / (2 * (1 - t ^ 2)) -
      t / (1 + t) * originalDegreeVariance G w / originalEdgeDensity G w := by
  classical
  have hmean := lawMean_le_on_support (orientedEdgeLaw_normalized G hw.1 hr)
    (fun z => originalEdgeDensity G (edgeReweight w t z.1 z.2)) R (by
      intro z hz
      by_cases he : G.Adj z.1 z.2
      · exact hcap _ _ he
      · simp [orientedEdgeLaw, he] at hz)
  rw [mean_edgeReweight_density G hw.1 hr t] at hmean
  have hmoment : lawMean w (fun v => weightedDegree G w v ^ 2) =
      originalDegreeVariance G w + originalEdgeDensity G w ^ 2 := by
    linarith only [originalDegreeVariance_identity G hw]
  rw [hmoment] at hmean
  have hplus : 0 < 1 + t := by linarith only [ht0]
  have hmul := mul_pos (sub_pos.mpr ht1) hplus
  have hsq : 0 < 1 - t ^ 2 := by nlinarith only [hmul]
  have hden : 0 < 2 * (1 - t ^ 2) := by positivity
  have hid : (R - t ^ 2 / 2) / (2 * (1 - t ^ 2)) -
      t / (1 + t) * originalDegreeVariance G w / originalEdgeDensity G w - energy G w =
      (R - ((1 - t) ^ 2 * originalEdgeDensity G w + t * (1 - t) *
        (2 * (originalDegreeVariance G w + originalEdgeDensity G w ^ 2) /
          originalEdgeDensity G w) + t ^ 2 / 2)) / (2 * (1 - t ^ 2)) := by
    have he : energy G w = originalEdgeDensity G w / 2 := by
      unfold originalEdgeDensity
      ring
    rw [he]
    field_simp [ne_of_gt hr, ne_of_gt hplus, ne_of_gt hsq, ne_of_gt hden]
    ring
  have hgap := div_nonneg (sub_nonneg.mpr hmean) hden.le
  rw [← hid] at hgap
  linarith only [hgap]

def interpolationCutCost (G : SimpleGraph V) (w : V → ℝ) (S : Set V) : ℝ :=
  energy G (restricted w S) + energy G (restricted w Sᶜ)

theorem edgeReweight_cut_lower (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : V) (S : Set V) :
    (1 - t) ^ 2 * interpolationCutCost G w S ≤
      interpolationCutCost G (edgeReweight w t a b) S := by
  classical
  have hpart (A : Set V) : (1 - t) ^ 2 * energy G (restricted w A) ≤
      energy G (restricted (edgeReweight w t a b) A) := by
    rw [← energy_scale]
    apply energy_mono
    · intro v
      by_cases hv : v ∈ A
      · simpa only [restricted, if_pos hv] using mul_nonneg (sub_nonneg.mpr ht1) (hw v)
      · simp [restricted, hv]
    · intro v
      by_cases hv : v ∈ A
      · simp only [restricted, if_pos hv, edgeReweight]
        have hpos := mul_nonneg ht0 ((edgeAtom_normalized a b).1 v)
        linarith only [hpos]
      · simp [restricted, hv]
  unfold interpolationCutCost
  rw [mul_add]
  exact add_le_add (hpart S) (hpart Sᶜ)

/-- Explicit high-density cut input. It is consumed here, not asserted true. -/
def InterpolationDenseCutInput (R b : ℝ) : Prop :=
  ∀ (G : SimpleGraph V), TriangleFree G → ∀ z : V → ℝ, Normalized z →
    R < originalEdgeDensity G z → ∃ S : Set V, interpolationCutCost G z S ≤ b

/-- L06: the density cap of each tilt is derived from the same original cut
lower bound and the visible BCL input; the variance inequality is not assumed. -/
theorem interpolated_variance_from_cuts (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (R b i t : ℝ) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hcuts : ∀ S : Set V, i ≤ interpolationCutCost G w S)
    (hi : b / (1 - t) ^ 2 < i)
    (hDense : InterpolationDenseCutInput (V := V) R b) :
    energy G w ≤ (R - t ^ 2 / 2) / (2 * (1 - t ^ 2)) -
      t / (1 + t) * originalDegreeVariance G w / originalEdgeDensity G w := by
  have hq : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
  have hi0 : 0 < i := lt_of_le_of_lt (div_nonneg hb hq.le) hi
  have htotal := hcuts Set.univ
  have hiE : i ≤ energy G w := by
    simpa [interpolationCutCost, restricted, energy] using htotal
  have hr : 0 < originalEdgeDensity G w := by
    unfold originalEdgeDensity
    linarith
  apply edge_variance_interpolation G hw hr t R ht0 ht1
  intro a c hac
  by_contra h
  have hR : R < originalEdgeDensity G (edgeReweight w t a c) := lt_of_not_ge h
  obtain ⟨S, hS⟩ := hDense G hTF (edgeReweight w t a c)
    (edgeReweight_normalized hw ht0.le ht1.le a c) hR
  have hl := edgeReweight_cut_lower G hw.1 t ht0.le ht1.le a c S
  have hiScaled := mul_le_mul_of_nonneg_left (hcuts S) hq.le
  have hstrict : b < (1 - t) ^ 2 * i := by
    have h' := (div_lt_iff₀ hq).mp hi
    nlinarith only [h']
  linarith only [hS, hl, hiScaled, hstrict]

theorem interpolated_energy_ceiling (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (R b i t : ℝ) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hcuts : ∀ S : Set V, i ≤ interpolationCutCost G w S)
    (hi : b / (1 - t) ^ 2 < i)
    (hDense : InterpolationDenseCutInput (V := V) R b) :
    energy G w ≤ (R - t ^ 2 / 2) / (2 * (1 - t ^ 2)) := by
  have h := interpolated_variance_from_cuts G hTF hw R b i t hb ht0 ht1 hcuts hi hDense
  have hr0 : 0 ≤ originalEdgeDensity G w := mul_nonneg (by norm_num) (energy_nonneg G hw.1)
  have hp : 0 ≤ t / (1 + t) * originalDegreeVariance G w / originalEdgeDensity G w := by
    apply div_nonneg
    · exact mul_nonneg (div_nonneg ht0.le (by linarith)) (originalDegreeVariance_nonnegative G hw.1)
    · exact hr0
  linarith only [h, hp]

theorem degree_variance_cap (G : SimpleGraph V) {w : V → ℝ} (hw : Normalized w)
    (a : ℝ) (hD : ∀ v, weightedDegree G w v ≤ a) :
    originalDegreeVariance G w ≤ originalEdgeDensity G w * (a - originalEdgeDensity G w) := by
  have hm : lawMean w (fun v => weightedDegree G w v ^ 2) ≤
      a * originalEdgeDensity G w := by
    have hpoint (v : V) : weightedDegree G w v ^ 2 ≤ a * weightedDegree G w v := by
      have hn := degree_nonnegative G w hw.1 v
      nlinarith only [mul_nonneg hn (sub_nonneg.mpr (hD v))]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      mul_le_mul_of_nonneg_left (hpoint v) (hw.1 v))
    change lawMean w (fun v => weightedDegree G w v ^ 2) ≤
      lawMean w (fun v => a * weightedDegree G w v) at hs
    rw [lawMean_smul] at hs
    simpa only [lawMean, weighted_degree_average, originalEdgeDensity] using hs
  rw [originalDegreeVariance_identity G hw]
  nlinarith only [hm]

theorem variance_cap_from_independence (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (a : ℝ)
    (hA : ∀ S : Set V, IndependentSet G S → setMass w S ≤ a) :
    originalDegreeVariance G w ≤ originalEdgeDensity G w * (a - originalEdgeDensity G w) := by
  apply degree_variance_cap G hw a
  intro v
  rw [← neighbor_mass]
  exact hA (neighborSites G v) (neighborhood_independent G hTF v)

/-- The exact rational ceiling used by the inherited C0 interpolation branch. -/
theorem interpolated_energy_one_over_42 (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (i : ℝ)
    (hcuts : ∀ S : Set V, i ≤ interpolationCutCost G w S)
    (hi : (1764 : ℝ) / 42025 < i)
    (hDense : InterpolationDenseCutInput (V := V) ((3197 : ℝ) / 10000) (1 / 25)) :
    energy G w ≤ (1408627 : ℝ) / 8815000 := by
  have hf : ((1 : ℝ) / 25) / (1 - (1 : ℝ) / 42) ^ 2 = (1764 : ℝ) / 42025 := by norm_num
  have hi' : ((1 : ℝ) / 25) / (1 - (1 : ℝ) / 42) ^ 2 < i := by rw [hf]; exact hi
  have h := interpolated_energy_ceiling G hTF hw ((3197 : ℝ) / 10000) (1 / 25) i (1 / 42)
    (by norm_num) (by norm_num) (by norm_num) hcuts hi' hDense
  norm_num at h
  exact h

#print axioms orientedEdgeLaw_normalized
#print axioms orientedEdgeLaw_endpoint_degree_mean
#print axioms originalDegreeVariance_identity
#print axioms edgeReweight_density
#print axioms edge_variance_interpolation
#print axioms interpolated_variance_from_cuts
#print axioms interpolated_energy_ceiling
#print axioms variance_cap_from_independence
#print axioms interpolated_energy_one_over_42

end Erdos128
