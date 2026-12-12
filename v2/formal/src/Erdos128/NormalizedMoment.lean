import Erdos128.GraphMoment
import Erdos128.CutHalves

open scoped BigOperators Classical

noncomputable section

namespace Erdos128

variable {V : Type*} [Fintype V]

/-- The auxiliary law on Y, supported on the same original vertex set. -/
def normalizedOn (w : V → ℝ) (Y : Set V) : V → ℝ :=
  fun v => restricted w Y v / setMass w Y

/-- Exactly the normalized M2 left-hand side, as a finite real sum. -/
def normalizedHighMoment (G : SimpleGraph V) (w : V → ℝ) (X Y : Set V) : ℝ :=
  ∑ v, if v ∈ Y ∧ (1 : ℝ) / 2 < crossDegree G w X v / setMass w X then
    normalizedOn w Y v * weightedDegree G (normalizedOn w Y) v else 0

theorem normalizedOn_normalized (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (Y : Set V) (hy : 0 < setMass w Y) : Normalized (normalizedOn w Y) := by
  constructor
  · intro v
    apply div_nonneg _ (le_of_lt hy)
    by_cases hv : v ∈ Y
    · simpa [restricted, hv] using hw v
    · simp [restricted, hv]
  · change (∑ v, restricted w Y v / setMass w Y) = 1
    rw [← Finset.sum_div]
    change setMass w Y / setMass w Y = 1
    exact div_self (ne_of_gt hy)

theorem normalizedOn_zero_off (w : V → ℝ) (Y : Set V) {v : V} (hv : v ∉ Y) :
    normalizedOn w Y v = 0 := by
  simp [normalizedOn, restricted, hv]

theorem energy_normalizedOn (G : SimpleGraph V) (w : V → ℝ)
    (Y : Set V) (hy : 0 < setMass w Y) :
    energy G (normalizedOn w Y) = energy G (restricted w Y) / (setMass w Y) ^ 2 := by
  have hf : normalizedOn w Y = fun v => (1 / setMass w Y) * restricted w Y v := by
    funext v
    simp [normalizedOn, div_eq_mul_inv, mul_comm]
  rw [hf, energy_scale]
  field_simp [ne_of_gt hy]

/-- All internal degrees use the normalized law, including when v is outside Y.
Its outside-Y moment contribution is zero because the law itself is zero. -/
theorem degree_normalizedOn (G : SimpleGraph V) (w : V → ℝ) (Y : Set V) (v : V) :
    weightedDegree G (normalizedOn w Y) v = crossDegree G w Y v / setMass w Y := by
  unfold weightedDegree normalizedOn crossDegree
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ Y <;> by_cases hadj : G.Adj v u <;> simp [restricted, hu, hadj]

/-- The same original cross-degree field, in the two normalizations W=c0/h. -/
theorem normalized_cross_field_identity (G : SimpleGraph V) (w : V → ℝ)
    (X Y : Set V) (hx : 0 < setMass w X) (hy : 0 < setMass w Y) (v : V) :
    crossDegree G w X v / setMass w X =
      (crossDegree G w X v / setMass w Y) / (setMass w X / setMass w Y) := by
  field_simp [ne_of_gt hx, ne_of_gt hy]

theorem strict_half_field_iff (G : SimpleGraph V) (w : V → ℝ)
    (X : Set V) (hx : 0 < setMass w X) (v : V) :
    ((1 : ℝ) / 2 < crossDegree G w X v / setMass w X) ↔
      v ∈ highCrossSet G w X := by
  change ((1 : ℝ) / 2 < crossDegree G w X v / setMass w X) ↔
    setMass w X < 2 * crossDegree G w X v
  rw [lt_div_iff₀ hx]
  constructor <;> intro h <;> linarith

/-- Exact normalized M2 on Y. X and Y may be arbitrary; in the cut application
Y is X-complement. Original capacities w and the auxiliary law remain distinct. -/
theorem normalized_M2 (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (X Y : Set V)
    (hx : 0 < setMass w X) (hy : 0 < setMass w Y) :
    normalizedHighMoment G w X Y ≤
      energy G (restricted w Y) / (setMass w Y) ^ 2 := by
  unfold normalizedHighMoment
  have hnu := normalizedOn_normalized w hw Y hy
  have heq :
      (∑ v, if v ∈ Y ∧ (1 : ℝ) / 2 < crossDegree G w X v / setMass w X then
        normalizedOn w Y v * weightedDegree G (normalizedOn w Y) v else 0) =
      ∑ v, if v ∈ highCrossSet G w X then
        normalizedOn w Y v * weightedDegree G (normalizedOn w Y) v else 0 := by
    apply Finset.sum_congr rfl
    intro v _
    simp only [strict_half_field_iff G w X hx v]
    by_cases hv : v ∈ Y
    · simp [hv]
    · simp [hv, normalizedOn_zero_off w Y hv]
  rw [heq]
  calc
    (∑ v, if v ∈ highCrossSet G w X then
        normalizedOn w Y v * weightedDegree G (normalizedOn w Y) v else 0) ≤
        energy G (normalizedOn w Y) :=
      high_cross_degree_moment G hTF w hw X (normalizedOn w Y) hnu.1
    _ = energy G (restricted w Y) / (setMass w Y) ^ 2 :=
      energy_normalizedOn G w Y hy

/-- The cut specialization, explicitly on Y=X-complement. -/
theorem normalized_M2_complement (G : SimpleGraph V) (hTF : TriangleFree G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (X : Set V)
    (hx : 0 < setMass w X) (hy : 0 < setMass w Xᶜ) :
    normalizedHighMoment G w X Xᶜ ≤
      energy G (restricted w Xᶜ) / (setMass w Xᶜ) ^ 2 :=
  normalized_M2 G hTF w hw X Xᶜ hx hy

end Erdos128
