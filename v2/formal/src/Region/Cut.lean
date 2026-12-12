import Erdos128.IndependentCompletion
import Erdos128.BCLWeightedTransfer
import Region.R609Scalar

/-! The two sides are always X = Sᶜ, Y = S, with S the heavier side.
The strict obstruction quantifies over actual physical halves. -/
noncomputable section
open scoped Classical
open Erdos128
namespace L128
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {S : Set V}

def StrictCE (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ f, PhysicalHalf w f → 1/50 < energy G f

def MaxCut (G : SimpleGraph V) (w : V → ℝ) (S : Set V) : Prop :=
  ∀ T, vertexCutCost G w S ≤ vertexCutCost G w T

def height (G : SimpleGraph V) (w : V → ℝ) (S : Set V) : ℝ :=
  let X := restricted w Sᶜ
  let Y := restricted w S
  let a := weightedDegree G Y
  let b := weightedDegree G X
  6 * (setMass w S * interaction G X Y - lawMean X (fun v => (a v)^2)
    - lawMean Y (fun v => a v * b v))

def cap : ℝ := 390625/4272489
def R1 (h : ℝ) := 0 ≤ h ∧ h ≤ cap / 2
def R2 (h : ℝ) := cap / 2 < h ∧ h ≤ cap

theorem StrictCE.independent_lt (h : StrictCE G w) (tf : TriangleFree G)
    (hw : Normalized w) (A : Set V) (hi : IndependentSet G A) : setMass w A < 2/5 := by
  by_contra! hA
  obtain ⟨f,hf,hE⟩ := independent_completion G tf hw (2/5) (by norm_num) A hi hA
  norm_num [completionPsi] at hE
  linarith [h f hf]

theorem StrictCE.degree_lt (h : StrictCE G w) (tf : TriangleFree G)
    (hw : Normalized w) (v : V) : weightedDegree G w v < 2/5 :=
  h.independent_lt tf hw _ (neighborhood_independent G tf v)

theorem side_nonneg (hw : Normalized w) (S : Set V) (v : V) : 0 ≤ restricted w S v := by
  unfold restricted
  split_ifs
  · exact hw.1 v
  · exact le_rfl

theorem side_degree_nonneg (G : SimpleGraph V) (hw : Normalized w) (S : Set V) (v : V) :
    0 ≤ weightedDegree G (restricted w S) v := by
  unfold weightedDegree
  apply Finset.sum_nonneg
  intro u _
  split_ifs
  · exact side_nonneg hw _ _
  · exact le_rfl

theorem sides_degree (G : SimpleGraph V) (w : V → ℝ) (S : Set V) (v : V) :
    weightedDegree G (restricted w S) v + weightedDegree G (restricted w Sᶜ) v =
    weightedDegree G w v := by
  unfold weightedDegree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ S <;> by_cases he : G.Adj v z <;> simp [restricted,hz,he]

theorem MaxCut.compl (h : MaxCut G w S) : MaxCut G w Sᶜ := by
  intro T
  simpa only [vertexCutCost,compl_compl,add_comm] using h T

theorem MaxCut.outside (h : MaxCut G w S) (hw : PositiveNormalized w) {v : V}
    (hv : v ∉ S) : weightedDegree G (restricted w Sᶜ) v ≤ weightedDegree G (restricted w S) v := by
  have he : restricted w (insert v S) = Function.update (restricted w S) v (w v) := by
    funext z
    by_cases hz : z = v
    · subst z; simp [restricted]
    · simp [restricted,hz]
  have hf : restricted w (insert v S)ᶜ = Function.update (restricted w Sᶜ) v 0 := by
    funext z
    by_cases hz : z = v
    · subst z; simp [restricted]
    · simp [restricted,hz]
  have ht := h (insert v S)
  unfold vertexCutCost at ht
  rw [he,hf,energy_update_coordinate,energy_update_coordinate,
    show restricted w S v = 0 by simp [restricted,hv],
    show restricted w Sᶜ v = w v by simp [restricted,hv]] at ht
  apply le_of_mul_le_mul_left _ (hw.1 v)
  linarith only [ht]

theorem MaxCut.inside (h : MaxCut G w S) (hw : PositiveNormalized w) {v : V}
    (hv : v ∈ S) : weightedDegree G (restricted w S) v ≤ weightedDegree G (restricted w Sᶜ) v := by
  simpa only [compl_compl] using h.compl.outside hw (v := v) (by simpa)

theorem MaxCut.internal_lt (h : MaxCut G w S) (hw : PositiveNormalized w)
    (tf : TriangleFree G) (ce : StrictCE G w) {v : V} (hv : v ∈ S) :
    weightedDegree G (restricted w S) v < 1/5 := by
  linarith only [h.inside hw hv, sides_degree G w S v,
    ce.degree_lt tf (positiveNormalized_normalized hw) v]

theorem MaxCut.cross (h : MaxCut G w S) (hw : PositiveNormalized w) :
    2 * energy G (restricted w S) ≤ interaction G (restricted w Sᶜ) (restricted w S) := by
  rw [← weighted_degree_average, interaction_eq_degree_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ S
  · exact mul_le_mul_of_nonneg_left (h.inside hw hv)
      (side_nonneg (positiveNormalized_normalized hw) _ _)
  · simp [restricted,hv]

theorem StrictCE.profiles (ce : StrictCE G w) (hw : Normalized w)
    (hy : 1/2 ≤ setMass w S) :
    2/25*(setMass w S)^2 < energy G (restricted w S) ∧
    1/50 < energy G (restricted w Sᶜ) +
      R609.d (setMass w S)*interaction G (restricted w Sᶜ) (restricted w S) +
      (R609.d (setMass w S))^2*energy G (restricted w S) := by
  let y := setMass w S
  have hp : 0 < y := by unfold y; linarith
  have hz : 0 ≤ 2*y-1 := by unfold y; linarith
  have hs : ∑ v, restricted w S v = (1 + (2*y-1))/2 := by
    change y = _
    ring
  have ha := ce _ (cutHalf1_feasible hw S _ hz hs)
  have hb := ce _ (cutHalf2_feasible hw S _ hz hs)
  unfold cutHalf1 at ha
  unfold cutHalf2 at hb
  rw [energy_scale, show 1 + (2*y-1) = 2*y by ring] at ha
  rw [energy_affine, show 1-1/(1+(2*y-1)) = R609.d (setMass w S) by
        change 1-1/(1+(2*y-1)) = (y-1/2)/y
        rw [show 1+(2*y-1)=2*y by ring]
        field_simp
        <;> ring] at hb
  refine ⟨?_,hb⟩
  change 2/25*y^2 < _
  field_simp at ha
  linarith only [(lt_div_iff₀ (by positivity : 0 < (2*y)^2)).mp ha]

theorem U_swap (G : SimpleGraph V) (X Y : V → ℝ) :
    lawMean X (neighborSecondDegree G Y) =
    lawMean Y (fun v => weightedDegree G Y v * weightedDegree G X v) := by
  have h : neighborSecondDegree G Y =
      weightedDegree G (fun z => Y z * weightedDegree G Y z) := by rfl
  rw [h, completion_degree_pair]
  unfold lawMean
  simp only [mul_assoc]

end L128
