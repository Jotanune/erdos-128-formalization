import Main_VegaDegree

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree

def integerPolar {n : ℕ} (a : Fin n → Fin n → ℕ) (u v : Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, u i * a i j * v j

abbrev TableHolds {n p : ℕ} (a : Fin n → Fin n → ℕ) (w f : Fin p → Fin n → ℕ)
    (scale num den : ℕ) : Prop :=
  0 < scale ∧ 0 < den ∧ (∀ r, ∑ i, w r i = scale) ∧ (∀ r, 2 * ∑ i, f r i = scale) ∧
  (∀ r i, f r i ≤ w r i) ∧
  ∀ r s, den * integerPolar a (f r) (f s) ≤ 2 * num * scale ^ 2

noncomputable def scaled {n : ℕ} (u : Fin n → ℕ) (s : ℕ) : V (Fin n) := fun i => (u i : ℝ) / s

theorem integral_polar {n : ℕ} (a : Fin n → Fin n → ℕ) (u v : Fin n → ℕ) (s : ℕ) :
    form (fun i j => (a i j : ℝ)) (scaled u s) (scaled v s) =
      (integerPolar a u v : ℝ) / (s : ℝ)^2 := by
  classical
  unfold form row integerPolar scaled
  push_cast
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem table_physical {n p : ℕ} {a : Fin n → Fin n → ℕ} {w f : Fin p → Fin n → ℕ}
    {scale num den : ℕ} (cert : TableHolds a w f scale num den) :
    (∀ r, capacities (scaled (w r) scale)) ∧ (∀ r, scaled (f r) scale ∈ halves (scaled (w r) scale)) ∧
    ∀ r t, form (fun i j => (a i j : ℝ)) (scaled (f r) scale) (scaled (f t) scale)/2 ≤ (num:ℝ)/den := by
  classical
  obtain ⟨sp,dp,weights,masses,boxes,paid⟩ := cert
  have pos : 0 < (scale:ℝ) := by exact_mod_cast sp
  have denpos : 0 < (den:ℝ) := by exact_mod_cast dp
  refine ⟨?_, ?_, ?_⟩
  · intro r
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) pos.le, ?_⟩
    change (∑ i, (w r i : ℝ) / scale) = 1
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, weights, mul_inv_cancel₀ pos.ne']
  · intro r
    refine ⟨fun i => ⟨div_nonneg (Nat.cast_nonneg _) pos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast boxes r i) pos.le⟩, ?_⟩
    change (∑ i, (f r i : ℝ) / scale) = 1 / 2
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
    have mass : (2:ℝ) * (∑ i, f r i : ℕ) = scale := by exact_mod_cast masses r
    field_simp [pos.ne']
    push_cast at mass
    linarith only [mass]
  · intro r t
    rw [integral_polar]
    have h : (den:ℝ) * (integerPolar a (f r) (f t) : ℝ) ≤ 2 * num * (scale:ℝ)^2 := by
      exact_mod_cast paid r t
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) denpos).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
    nlinarith only [h]

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.integral_polar
#print axioms SparseHalfSuite.VegaDegree.table_physical
