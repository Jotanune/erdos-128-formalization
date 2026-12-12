import Erdos128.GramFactor
import Erdos128.PhysicalDuality
import Mathlib.Data.Finset.Max

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

def referenceSign (G : SimpleGraph V) (b v : V) : ℝ := if G.Adj b v then 1 else -1

def neighborhoodSide (G : SimpleGraph V) (b v : V) : Bool := decide (G.Adj b v)

def neighborhoodBlock (G : SimpleGraph V) (b u v : V) : ℝ :=
  if G.Adj u v ∧ neighborhoodSide G b u ≠ neighborhoodSide G b v then 1 else 0

def blockMass (G : SimpleGraph V) (nu : V → ℝ) (b : V) : ℝ :=
  ∑ u, ∑ v, nu u * nu v * neighborhoodBlock G b u v

def residualEnergy (G : SimpleGraph V) (nu : V → ℝ) (b : V) : ℝ :=
  energy G (restricted nu (neighborSites G b)ᶜ)

omit [Fintype V] in
theorem referenceSign_eq_indicator (G : SimpleGraph V) (b v : V) :
    referenceSign G b v = 2 * (if G.Adj b v then (1 : ℝ) else 0) - 1 := by
  by_cases h : G.Adj b v <;> norm_num [referenceSign, h]

/-- The deleted oriented mass is 2J_b, with J_b an undirected energy. -/
theorem neighborhood_block_mass (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (b : V) : blockMass G nu b = 2 * energy G nu - 2 * residualEnergy G nu b := by
  have hpoint (u v : V) : nu u * nu v * neighborhoodBlock G b u v =
      (if G.Adj u v then nu u * nu v else 0) -
        (if G.Adj u v then restricted nu (neighborSites G b)ᶜ u *
          restricted nu (neighborSites G b)ᶜ v else 0) := by
    by_cases huv : G.Adj u v
    · by_cases hbu : G.Adj b u
      · have hbv : ¬ G.Adj b v := fun h => hTF b u v hbu huv (G.symm h)
        simp [neighborhoodBlock, neighborhoodSide, huv, hbu, hbv, restricted, neighborSites]
      · by_cases hbv : G.Adj b v <;>
          simp [neighborhoodBlock, neighborhoodSide, huv, hbu, hbv, restricted, neighborSites]
    · simp [neighborhoodBlock, huv]
  have hs : blockMass G nu b =
      (∑ u, ∑ v, if G.Adj u v then nu u * nu v else 0) -
        ∑ u, ∑ v, if G.Adj u v then restricted nu (neighborSites G b)ᶜ u *
          restricted nu (neighborSites G b)ᶜ v else 0 := by
    simp only [blockMass, hpoint, Finset.sum_sub_distrib]
  rw [hs]
  unfold residualEnergy energy
  ring

theorem neighborhood_block_norm (G : SimpleGraph V) (nu : V → ℝ) (b : V) :
    kernelNormSq nu (neighborhoodBlock G b) = blockMass G nu b := by
  unfold kernelNormSq blockMass
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  unfold neighborhoodBlock
  split_ifs <;> simp

/-- A graph-theoretic bound before averaging the sign reference. -/
theorem neighborhood_block_reference_pairing (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v) (b0 b : V) :
    kernelPairing nu (neighborhoodBlock G b0)
      (fun u v => referenceSign G b u * referenceSign G b v) ≤
        -blockMass G nu b0 + 4 * residualEnergy G nu b := by
  have hpoint (u v : V) :
      nu u * nu v * neighborhoodBlock G b0 u v *
        (referenceSign G b u * referenceSign G b v) ≤
      -(nu u * nu v * neighborhoodBlock G b0 u v) +
        2 * (if G.Adj u v then restricted nu (neighborSites G b)ᶜ u *
          restricted nu (neighborSites G b)ᶜ v else 0) := by
    by_cases hblock : G.Adj u v ∧ neighborhoodSide G b0 u ≠ neighborhoodSide G b0 v
    · have huv := hblock.1
      by_cases hbu : G.Adj b u
      · have hbv : ¬ G.Adj b v := fun h => hTF b u v hbu huv (G.symm h)
        simp [neighborhoodBlock, hblock, referenceSign, huv, hbu, hbv, restricted, neighborSites]
      · by_cases hbv : G.Adj b v
        · simp [neighborhoodBlock, hblock, referenceSign, huv, hbu, hbv, restricted, neighborSites]
        · simp [neighborhoodBlock, hblock, referenceSign, huv, hbu, hbv, restricted, neighborSites]
          nlinarith
    · have hr (z : V) : 0 ≤ restricted nu (neighborSites G b)ᶜ z := by
        by_cases hz : G.Adj b z <;> simp [restricted, neighborSites, hz, hnu z]
      have hres : 0 ≤ (if G.Adj u v then restricted nu (neighborSites G b)ᶜ u *
          restricted nu (neighborSites G b)ᶜ v else 0) := by
        split_ifs
        · exact mul_nonneg (hr u) (hr v)
        · exact le_rfl
      simp only [neighborhoodBlock, if_neg hblock, mul_zero, zero_mul, neg_zero, zero_add]
      exact mul_nonneg (by norm_num) hres
  have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpoint u v
  have hright : (∑ u, ∑ v,
      (-(nu u * nu v * neighborhoodBlock G b0 u v) +
        2 * (if G.Adj u v then restricted nu (neighborSites G b)ᶜ u *
          restricted nu (neighborSites G b)ᶜ v else 0))) =
      -blockMass G nu b0 + 4 * residualEnergy G nu b := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      blockMass, residualEnergy, energy]
    ring
  rw [hright] at hs
  exact hs

theorem kernelPairing_gram_average (nu pi : V → ℝ) (A : V → V → ℝ)
    (g : V → V → ℝ) :
    kernelPairing nu A (gramKernel pi g) =
      lawMean pi (fun b => kernelPairing nu A (fun u v => g b u * g b v)) := by
  simp only [kernelPairing, gramKernel, lawMean, Finset.mul_sum]
  calc
    (∑ u, ∑ v, ∑ b, nu u * nu v * A u v * (pi b * g b u * g b v)) =
        ∑ u, ∑ b, ∑ v, nu u * nu v * A u v * (pi b * g b u * g b v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ u, ∑ v, nu u * nu v * A u v * (pi b * g b u * g b v) := by
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ u, ∑ v, pi b * (nu u * nu v * A u v * (g b u * g b v)) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- The negative trace estimate is derived from adjacency and TF. -/
theorem neighborhood_block_gram_pairing (G : SimpleGraph V) (hTF : TriangleFree G)
    (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v) {pi : V → ℝ} (hpi : Normalized pi) (b0 : V) :
    kernelPairing nu (neighborhoodBlock G b0) (gramKernel pi (referenceSign G)) ≤
      -blockMass G nu b0 + 4 * referenceResidualMean G nu pi := by
  rw [kernelPairing_gram_average]
  have hs : lawMean pi (fun b => kernelPairing nu (neighborhoodBlock G b0)
      (fun u v => referenceSign G b u * referenceSign G b v)) ≤
      lawMean pi (fun b => -blockMass G nu b0 + 4 * residualEnergy G nu b) :=
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (neighborhood_block_reference_pairing G hTF nu hnu b0 b) (hpi.1 b)
  have hid : lawMean pi (fun b => -blockMass G nu b0 + 4 * residualEnergy G nu b) =
      -blockMass G nu b0 + 4 * referenceResidualMean G nu pi := by
    rw [lawMean_add, lawMean_const hpi, lawMean_smul]
    rfl
  rwa [hid] at hs

/-- Select a genuine positive-mass reference, allowing other masses to be zero. -/
theorem exists_positive_mass_le_mean {pi : V → ℝ} (hpi : Normalized pi) (J : V → ℝ) :
    ∃ b, 0 < pi b ∧ J b ≤ lawMean pi J := by
  have hex : ∃ b, 0 < pi b := by
    by_contra hn
    push_neg at hn
    have hz : ∀ b, pi b = 0 := fun b => le_antisymm (hn b) (hpi.1 b)
    have hs : (∑ b, pi b) = 0 := by simp [hz]
    have hmass := hpi.2
    linarith
  let s := Finset.univ.filter (fun b => 0 < pi b)
  obtain ⟨c, hc⟩ := hex
  have hne : s.Nonempty := ⟨c, by simp [s, hc]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s J hne
  refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
  calc
    J b = lawMean pi (fun _ => J b) := (lawMean_const hpi _).symm
    _ ≤ lawMean pi J := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : 0 < pi v
      · exact mul_le_mul_of_nonneg_left (hmin v (by simp [s, hv])) (hpi.1 v)
      · have hz : pi v = 0 := le_antisymm (le_of_not_gt hv) (hpi.1 v)
        simp [hz]

/-- Exact monotonic comparison; all denominator and squaring guards are explicit. -/
theorem uniform_purity_scalar (J a z P : ℝ) (hJ : 0 ≤ J) (ha : 4 * J < a)
    (haz : a ≤ z) (hP : 2 * (z - 4 * J) ^ 2 ≤ z * P) :
    2 * (a - 4 * J) ^ 2 / a ≤ P := by
  have ha0 : 0 < a := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le ha0 haz
  have hjz : 4 * J ≤ z := by linarith
  have hmul : (4 * J) * (4 * J) ≤ a * z :=
    mul_le_mul ha.le hjz (by positivity) ha0.le
  have hfac : 0 ≤ (z - a) * (a * z - 16 * J ^ 2) :=
    mul_nonneg (sub_nonneg.mpr haz) (by nlinarith only [hmul])
  have hs := mul_le_mul_of_nonneg_left hP ha0.le
  apply (div_le_iff₀ ha0).mpr
  apply (mul_le_mul_right hz0).mp
  nlinarith only [hfac, hs]

theorem uniform_purity_of_reference (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu pi : V → ℝ} (hnu : Normalized nu) (hpi : Normalized pi)
    (b0 : V) (J : ℝ) (hJ : 0 ≤ J) (hbar : referenceResidualMean G nu pi ≤ J)
    (hb : residualEnergy G nu b0 ≤ J) (hr : 6 * J < 2 * energy G nu) :
    2 * (2 * energy G nu - 6 * J) ^ 2 / (2 * energy G nu - 2 * J) ≤
      kernelNormSq nu (gramKernel pi (referenceSign G)) := by
  let z := blockMass G nu b0
  let t := kernelPairing nu (neighborhoodBlock G b0) (gramKernel pi (referenceSign G))
  have hm := neighborhood_block_mass G hTF nu b0
  have haz : 2 * energy G nu - 2 * J ≤ z := by dsimp [z]; linarith
  have hguard : 4 * J < 2 * energy G nu - 2 * J := by linarith
  have hz : 4 * J < z := lt_of_lt_of_le hguard haz
  have ht : t ≤ -z + 4 * J := by
    have h := neighborhood_block_gram_pairing G hTF nu hnu.1 hpi b0
    dsimp [t, z]
    linarith
  have hsquare : (z - 4 * J) ^ 2 ≤ t ^ 2 := by
    have hprod := mul_nonneg (show 0 ≤ -t - (z - 4 * J) by linarith)
      (show 0 ≤ -t + (z - 4 * J) by linarith)
    nlinarith only [hprod]
  have hgram := finite_gram_factor_two nu hnu.1 (neighborhoodSide G b0) pi hpi.1
    (referenceSign G) (neighborhoodBlock G b0) (by
      intro u v hside
      simp [neighborhoodBlock, hside])
  rw [neighborhood_block_norm] at hgram
  have hP : 2 * (z - 4 * J) ^ 2 ≤ z * kernelNormSq nu (gramKernel pi (referenceSign G)) := by
    dsimp [t, z] at hsquare ⊢
    nlinarith only [hsquare, hgram]
  have h := uniform_purity_scalar J (2 * energy G nu - 2 * J) z
    (kernelNormSq nu (gramKernel pi (referenceSign G))) hJ hguard haz hP
  convert h using 1
  ring

/-- Uniform graph purity L17, with the reference and its trace bound constructed. -/
theorem uniform_graph_purity (G : SimpleGraph V) (hTF : TriangleFree G)
    {nu pi : V → ℝ} (hnu : Normalized nu) (hpi : Normalized pi)
    (J : ℝ) (hJ : 0 ≤ J) (hbar : referenceResidualMean G nu pi ≤ J)
    (hr : 6 * J < 2 * energy G nu) :
    2 * (2 * energy G nu - 6 * J) ^ 2 / (2 * energy G nu - 2 * J) ≤
      kernelNormSq nu (gramKernel pi (referenceSign G)) := by
  obtain ⟨b, _, hb⟩ := exists_positive_mass_le_mean hpi (residualEnergy G nu)
  have hbJ : residualEnergy G nu b ≤ J := le_trans hb hbar
  exact uniform_purity_of_reference G hTF hnu hpi b J hJ hbar hbJ hr

end Erdos128
