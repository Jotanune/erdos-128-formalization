import Verify.PSD

/-! Block majorant for the absolute imbalance. Both sign choices use the
same block. No sign hypothesis on the first multiplier is necessary. -/
namespace L128.PSD
noncomputable section
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I]

def quad (A : I → I → ℝ) (p : I → ℝ) : ℝ := ∑ i, ∑ j, p i*p j*A i j

def mult (q p : I → ℝ) : ℝ := (∑ i, q i * p i)^2

def block (X Z V : I → I → ℝ) (q : I → ℝ) : I ⊕ I → I ⊕ I → ℝ
  | .inl i, .inl j => X i j
  | .inl i, .inr j => -q i*q j + Z i j
  | .inr i, .inl j => -q i*q j - Z i j
  | .inr i, .inr j => V i j

theorem mult_nonneg (q p : I → ℝ) : 0 ≤ mult q p := sq_nonneg _

theorem mult_eq (q p : I → ℝ) : mult q p = ∑ i, ∑ j, p i*p j*(q i*q j) := by
  rw [mult,sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem block_expand (X Z V : I → I → ℝ) (q p : I → ℝ) (u v : ℝ) :
    quad (block X Z V q) (Sum.elim (fun i => u*p i) (fun i => v*p i)) =
      u^2*quad X p + v^2*quad V p - 2*u*v*mult q p := by
  rw [mult_eq]
  simp only [quad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, block,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem block_bound {X Z V : I → I → ℝ} {q : I → ℝ}
    (h : Semidefinite (block X Z V q)) (p : I → ℝ) (u d : ℝ) :
    2*u*|d| * mult q p ≤ u^2*quad X p + d^2*quad V p := by
  have he : 0 ≤ quad (block X Z V q) (Sum.elim (fun i => u*p i) (fun i => |d| * p i)) :=
    h.2 _
  rw [block_expand,sq_abs] at he
  exact sub_nonneg.mp he

theorem scalar_bound {z : ℝ} (hz : 0 < z) (u d : ℝ) :
    2*u*|d| * 1 ≤ u^2*(1/z) + d^2*z := by
  have h := sq_nonneg (u-z*|d|)
  apply le_of_mul_le_mul_left _ hz
  field_simp
  nlinarith only [h,congrArg (fun t : ℝ => z^2*t) (sq_abs d)]

end
end L128.PSD
#print axioms L128.PSD.block_bound
