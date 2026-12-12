import Erdos128.PhysicalDuality
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V B : Type*} [Fintype V] [Fintype B]

theorem degree_nonnegative (G : SimpleGraph V) (nu : V → ℝ) (hnu : ∀ v, 0 ≤ nu v)
    (v : V) : 0 ≤ weightedDegree G nu v := by
  apply Finset.sum_nonneg
  intro u _
  by_cases hu : G.Adj v u <;> simp [hu, hnu u]

/-- Only the positive-degree-mean theorems below assert that this is a law. -/
def degreeLaw (G : SimpleGraph V) (nu : V → ℝ) (v : V) : ℝ :=
  nu v * weightedDegree G nu v / (2 * energy G nu)

theorem degreeLaw_normalized (G : SimpleGraph V) {nu : V → ℝ} (hnu : Normalized nu)
    (hr : 0 < 2 * energy G nu) : Normalized (degreeLaw G nu) := by
  constructor
  · intro v
    exact div_nonneg (mul_nonneg (hnu.1 v) (degree_nonnegative G nu hnu.1 v)) hr.le
  · unfold degreeLaw
    rw [← Finset.sum_div, weighted_degree_average G nu]
    exact div_self (ne_of_gt hr)

/-- Exact change of measure for any real observable, including signed ones. -/
theorem degreeLaw_reweight (G : SimpleGraph V) (nu A : V → ℝ)
    (hr : 0 < 2 * energy G nu) :
    (2 * energy G nu) * lawMean (degreeLaw G nu) A =
      lawMean nu (fun v => weightedDegree G nu v * A v) := by
  unfold lawMean degreeLaw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  field_simp [ne_of_gt hr]
  ring

def degreeAbsBias (G : SimpleGraph V) (nu W : V → ℝ) : ℝ :=
  lawMean (degreeLaw G nu) (fun v => |2 * W v - 1|)

theorem degreeAbsBias_reweight (G : SimpleGraph V) (nu W : V → ℝ)
    (hr : 0 < 2 * energy G nu) :
    (2 * energy G nu) * degreeAbsBias G nu W =
      lawMean nu (fun v => weightedDegree G nu v * |2 * W v - 1|) :=
  degreeLaw_reweight G nu (fun v => |2 * W v - 1|) hr

def productLaw (pi : B → ℝ) (rho : V → ℝ) (z : B × V) : ℝ := pi z.1 * rho z.2

theorem productLaw_normalized {pi : B → ℝ} {rho : V → ℝ}
    (hpi : Normalized pi) (hrho : Normalized rho) : Normalized (productLaw pi rho) := by
  constructor
  · intro z
    exact mul_nonneg (hpi.1 z.1) (hrho.1 z.2)
  · change (∑ z ∈ (Finset.univ : Finset B) ×ˢ (Finset.univ : Finset V),
      pi z.1 * rho z.2) = 1
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, hrho.2, mul_one, hpi.2]

/-- Factorization is for the explicitly constructed product law. -/
theorem productLaw_separable (pi : B → ℝ) (rho : V → ℝ) (A : B → ℝ) (F : V → ℝ) :
    lawMean (productLaw pi rho) (fun z => A z.1 * F z.2) =
      lawMean pi A * lawMean rho F := by
  change (∑ z ∈ (Finset.univ : Finset B) ×ˢ (Finset.univ : Finset V),
    pi z.1 * rho z.2 * (A z.1 * F z.2)) = _
  rw [Finset.sum_product]
  simp only [lawMean, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem original_degreeLaw_normalized (G : SimpleGraph V) {w : V → ℝ}
    (hw : Normalized w) (T : ℝ) (hT : 0 < T) (hNo : NoCheapHalf G w T)
    (Y : Set V) (hy : (1 : ℝ) / 2 < setMass w Y) :
    Normalized (degreeLaw G (normalizedOn w Y)) := by
  have hy0 : 0 < setMass w Y := by linarith
  exact degreeLaw_normalized G (normalizedOn_normalized w hw.1 Y hy0)
    (original_degree_mean_pos G hw T hT hNo Y hy)

/-- The original physical dual now bounds the bias of a constructed law. -/
theorem original_degree_bias_bound (G : SimpleGraph V) (hTF : TriangleFree G)
    {w : V → ℝ} (hw : Normalized w) (T : ℝ) (hT : 0 < T) (hNo : NoCheapHalf G w T)
    (X : Set V) (hx : 0 < setMass w X) (hy : (1 : ℝ) / 2 < setMass w Xᶜ)
    (a e B K N C : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hpoint : ∀ v, 0 < normalizedOn w Xᶜ v →
      cutDualValue G w X T a e B K N v + weightedDegree G (normalizedOn w Xᶜ) v *
        |2 * weightedDegree G (normalizedOn w X) v - 1| ≤ C) :
    (2 * energy G (normalizedOn w Xᶜ)) *
      degreeAbsBias G (normalizedOn w Xᶜ) (weightedDegree G (normalizedOn w X)) ≤
        C + cutDualOffset G w X T B K := by
  rw [degreeAbsBias_reweight G _ _ (original_degree_mean_pos G hw T hT hNo Xᶜ hy)]
  exact original_dual_abs_bound G hTF hw T hNo X hx hy a e B K N C hB hK hN hpoint

end Erdos128
