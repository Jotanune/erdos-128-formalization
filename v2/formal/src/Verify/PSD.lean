import Verify.Flags

/-! Finite rational Gram certificates. Rectangular factors accommodate
singular matrices. Separate row and column index types prevent a dimension
mismatch. A factor can be used directly, or compared with an input matrix. -/
namespace L128.PSD
open Erdos128 Flags
variable {I B : Type*} [Fintype I] [Fintype B]

def matrix (p : B → ℚ) (L : B → I → ℚ) (i j : I) := ∑ b, p b * L b i * L b j

def check (A : I → I → ℚ) (p : B → ℚ) (L : B → I → ℚ) : Bool :=
  decide ((∀ b, 0 ≤ p b) ∧ (∀ i j, A i j = matrix p L i j))

def Semidefinite (A : I → I → ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ x : I → ℝ, 0 ≤ ∑ i, ∑ j, x i * x j * A i j

theorem gram (p : B → ℝ) (L : B → I → ℝ) (hp : ∀ b, 0 ≤ p b) :
    Semidefinite (fun i j => lawMean p fun b => L b i * L b j) := by
  constructor
  · intro i j
    simp only [mul_comm (L _ i) (L _ j)]
  · intro x
    rw [gram_id p L x]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hp _) (sq_nonneg _)

theorem sound {A : I → I → ℚ} {p : B → ℚ} {L : B → I → ℚ}
    (hc : check A p L = true) : Semidefinite (fun i j => (A i j : ℝ)) := by
  simp only [check,decide_eq_true_eq] at hc
  have he : (fun i j => (A i j : ℝ)) =
      (fun i j => lawMean (fun b => (p b : ℝ)) fun b => (L b i : ℝ)*L b j) := by
    funext i j
    simp only [hc.2,matrix,lawMean]
    rw [show (↑(∑ b, p b * L b i * L b j) : ℝ) = _ from
      map_sum (Rat.castHom ℝ) (fun b => p b * L b i * L b j) Finset.univ]
    simp [mul_assoc]
  rw [he]
  exact gram _ (fun b i => (L b i : ℝ)) (fun b => by exact_mod_cast hc.1 b)

/-- Entrywise contraction of a dual Gram with any primal PSD. Both
off-diagonal orders are present. -/
theorem contract {A : I → I → ℝ} (ha : Semidefinite A)
    (p : B → ℝ) (L : B → I → ℝ) (hp : ∀ b, 0 ≤ p b) :
    0 ≤ ∑ i, ∑ j, A i j * lawMean p (fun b => L b i * L b j) := by
  have he : (∑ i, ∑ j, A i j * lawMean p (fun b => L b i * L b j)) =
      ∑ b, p b * (∑ i, ∑ j, L b i * L b j * A i j) := by
    simp only [lawMean,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hp _) (ha.2 (L b))

/-- The extension distribution and the weights on the common roots have
different roles. The latter can include nonnegative localizers. -/
theorem flag_psd {R A : Type*} [Fintype R] [Fintype A] (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (p : A → ℝ) (f : R → I → A → ℝ) : Semidefinite (joint w p f) := by
  have he : joint w p f = fun i j => lawMean w (fun r => lawMean p (f r i) * lawMean p (f r j)) :=
    funext fun i => funext fun j => joint_gram w p f i j
  rw [he]
  exact gram w (fun r i => lawMean p (f r i)) hw

/-- Duality of the three-dimensional Lorentz cone. -/
theorem lorentz {x y z a b c : ℝ} (hx : 0 ≤ x) (h : y^2+z^2 ≤ x^2)
    (ha : 0 ≤ a) (k : b^2+c^2 ≤ a^2) : 0 ≤ a*x + b*y + c*z := by
  have hu : (b*y+c*z)^2 ≤ (a*x)^2 := by
    have hm := mul_le_mul k h (by positivity) (sq_nonneg a)
    linarith only [hm,sq_nonneg (b*z-c*y)]
  nlinarith only [hu,mul_nonneg ha hx]

theorem theta (t : ℝ) {x y z : ℝ} (hx : 0 ≤ x) (h : y^2+z^2 ≤ x^2) :
    0 ≤ ((1+t^2)/2)*x + t*y + ((1-t^2)/2)*z :=
  lorentz hx h (by positivity) (le_of_eq (by ring))

end L128.PSD
#print axioms L128.PSD.sound
#print axioms L128.PSD.flag_psd
#print axioms L128.PSD.contract
