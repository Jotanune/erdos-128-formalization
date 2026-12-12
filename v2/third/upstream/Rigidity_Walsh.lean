import R3_Extremum
namespace SparseHalfSuite.Cube
/- Vertices are written in binary order; the twelve cross terms each flip one bit. -/
noncomputable section
def total (p : Fin 8 → ℝ) : ℝ :=
  p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7
def bitX (p : Fin 8 → ℝ) : ℝ :=
  p 0 - p 1 + p 2 - p 3 + p 4 - p 5 + p 6 - p 7
def bitY (p : Fin 8 → ℝ) : ℝ :=
  p 0 + p 1 - p 2 - p 3 + p 4 + p 5 - p 6 - p 7
def pairXY (p : Fin 8 → ℝ) : ℝ :=
  p 0 - p 1 - p 2 + p 3 + p 4 - p 5 - p 6 + p 7
def bitZ (p : Fin 8 → ℝ) : ℝ :=
  p 0 + p 1 + p 2 + p 3 - p 4 - p 5 - p 6 - p 7
def pairXZ (p : Fin 8 → ℝ) : ℝ :=
  p 0 - p 1 + p 2 - p 3 - p 4 + p 5 - p 6 + p 7
def pairYZ (p : Fin 8 → ℝ) : ℝ :=
  p 0 + p 1 - p 2 - p 3 - p 4 - p 5 + p 6 + p 7
def parity (p : Fin 8 → ℝ) : ℝ :=
  p 0 - p 1 - p 2 + p 3 - p 4 + p 5 + p 6 - p 7
def bill (p : Fin 8 → ℝ) : ℝ :=
  (p 0)^2 + (p 1)^2 + (p 2)^2 + (p 3)^2 + (p 4)^2 + (p 5)^2 + (p 6)^2 + (p 7)^2 +
  p 0 * p 1 + p 0 * p 2 + p 0 * p 4 + p 1 * p 3 + p 1 * p 5 + p 2 * p 3 + p 2 * p 6 + p 3 * p 7 + p 4 * p 5 + p 4 * p 6 + p 5 * p 7 + p 6 * p 7
theorem walsh_parseval (p : Fin 8 → ℝ) :
    16 * bill p = 5*(total p)^2 + 3*((bitX p)^2+(bitY p)^2+(bitZ p)^2)
      + (pairXY p)^2 + (pairXZ p)^2 + (pairYZ p)^2 - (parity p)^2 := by
  unfold bill total bitX bitY pairXY bitZ pairXZ pairYZ parity
  ring

theorem normalized_parity {p : Fin 8 → ℝ} (nn : ∀ i, 0 ≤ p i) (hp : total p = 1) :
    -1 ≤ parity p ∧ parity p ≤ 1 := by
  unfold total at hp
  unfold parity
  constructor <;> linarith only [hp,nn 0,nn 1,nn 2,nn 3,nn 4,nn 5,nn 6,nn 7]

theorem cube_equality {p : Fin 8 → ℝ} (nn : ∀ i,0 ≤ p i)
    (hp : total p = 1) (hx : bitX p=0) (hy : bitY p=0) (hz : bitZ p=0) :
    1/4 ≤ bill p ∧ (bill p = 1/4 ↔
      (parity p = 1 ∨ parity p = -1) ∧ pairXY p=0 ∧ pairXZ p=0 ∧ pairYZ p=0) := by
  have id := walsh_parseval p
  rw [hp,hx,hy,hz] at id
  obtain ⟨hl,hu⟩ := normalized_parity nn hp
  have b := mul_nonneg (show 0≤1-parity p by linarith) (show 0≤1+parity p by linarith)
  have s₁ := sq_nonneg (pairXY p)
  have s₂ := sq_nonneg (pairXZ p)
  have s₃ := sq_nonneg (pairYZ p)
  refine ⟨by nlinarith,?_,?_⟩
  · intro eq
    have zp : (parity p - 1)*(parity p+1)=0 := by nlinarith
    have ends : parity p=1 ∨ parity p= -1 := by
      rcases mul_eq_zero.mp zp with h|h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ⟨ends,by nlinarith,by nlinarith,by nlinarith⟩
  · rintro ⟨h,a,b,c⟩; rcases h with h|h <;> rw [h,a,b,c] at id <;> linarith

theorem invert_at_equality {p : Fin 8 → ℝ} (hp : total p=1)
    (hx : bitX p=0) (hy : bitY p=0) (hz : bitZ p=0)
    (hxy : pairXY p=0) (hxz : pairXZ p=0) (hyz : pairYZ p=0) :
    8 * p 0 = 1 + parity p ∧
      8 * p 1 = 1 - parity p ∧
      8 * p 2 = 1 - parity p ∧
      8 * p 3 = 1 + parity p ∧
      8 * p 4 = 1 - parity p ∧
      8 * p 5 = 1 + parity p ∧
      8 * p 6 = 1 + parity p ∧
      8 * p 7 = 1 - parity p := by
  unfold total bitX bitY bitZ pairXY pairXZ pairYZ at *
  unfold parity
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem hamming_purchase {a n : ℝ} (h : 1/50 ≤ 1/25-a/5-n/10) :
    2*a+n ≤ 1/5 := by linarith
end
end SparseHalfSuite.Cube
#print axioms SparseHalfSuite.Cube.walsh_parseval
#print axioms SparseHalfSuite.Cube.normalized_parity
#print axioms SparseHalfSuite.Cube.cube_equality
#print axioms SparseHalfSuite.Cube.invert_at_equality
#print axioms SparseHalfSuite.Cube.hamming_purchase
