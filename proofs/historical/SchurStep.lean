import Residual
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] {V : Type}

/-- Bilinear form on the remaining coordinates after removing a pivot. -/
private def quadratic (is : List V) (b : V → V → R) (x : V → R) :=
  total is fun i => x i * total is (fun j => b i j * x j)

private theorem row_update (is : List V) (b c x : V → R) (k : R) :
    total is (fun j => (b j-k*c j)*x j) =
    total is (fun j => b j*x j)-k*total is (fun j => c j*x j) := by
  induction is with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind

private theorem outer_update (is : List V) (a c x : V → R) (k : R) :
    total is (fun i => x i*(a i-c i*k)) =
    total is (fun i => x i*a i)-k*total is (fun i => c i*x i) := by
  induction is with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind

/-- One step of symmetric elimination gives an exact congruence, including
off-diagonal terms of the full trailing block, over any field. -/
theorem schur_congruence (is : List V) (b : V → V → R) (c x : V → R)
    (pivot t : R) (nz : pivot ≠ 0) :
    let ell := total is (fun i => c i*x i)
    pivot*t*t + 2*t*ell + quadratic is b x =
      pivot*(t+pivot⁻¹*ell)*(t+pivot⁻¹*ell) +
      quadratic is (fun i j => b i j - (c i*pivot⁻¹)*c j) x := by
  dsimp only
  unfold quadratic
  simp only [row_update]
  let d := total is (fun i => c i*x i)
  have changeRow : (fun i => x i * (total is (fun j => b i j*x j) -
       (c i*pivot⁻¹)*total is (fun j => c j*x j))) =
      (fun i => x i * (total is (fun j => b i j*x j) - c i*(pivot⁻¹*d))) := by
    funext i; unfold d; grind
  rw [changeRow,outer_update]
  have hi := Field.mul_inv_cancel nz
  change pivot*t*t+2*t*d+_ = pivot*(t+pivot⁻¹*d)*(t+pivot⁻¹*d)+(_-(pivot⁻¹*d)*d)
  calc
    _ = pivot*t*t + (pivot*pivot⁻¹)*(2*t*d) +
      (pivot*pivot⁻¹)*(pivot⁻¹*d*d) +
      (total is (fun i => x i*total is (fun j => b i j*x j))-pivot⁻¹*d*d) := by rw [hi]; grind
    _ = _ := by grind

#print axioms schur_congruence
end SparseHalf
