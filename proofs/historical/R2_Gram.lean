import R2_Sphere
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {I J K : Type}

private theorem tadd (vs : List I) (a b : I → R) :
    total vs (fun i => a i+b i)=total vs a+total vs b := by
  induction vs with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind
private theorem tmul (vs : List I) (a : R) (b : I → R) :
    total vs (fun i => a*b i)=a*total vs b := by
  induction vs with
  | nil => simp [total]; grind
  | cons i l ih => simp only [total,ih]; grind
private theorem tswap (xs : List I) (ys : List J) (f : I → J → R) :
    total xs (fun x => total ys (f x))=total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons j l ih => simp only [total,←ih,Semiring.zero_add]
  | cons i l ih => simp only [total,tadd,ih]
private theorem nonnegSum (xs : List I) (a : I → R) (h : ∀ i, 0≤a i) : 0≤total xs a := by
  induction xs with
  | nil => exact Preorder.le_refl _
  | cons i l ih => simpa only [total,Semiring.zero_add] using sum_bounds (h i) ih
private theorem sqpos (x : R) : 0≤x*x := by
  rcases LinearOrder.le_total 0 x with h|h
  · exact Ring.IsOrdered.mul_nonneg h h
  · exact Ring.IsOrdered.mul_nonneg_of_nonpos_of_nonpos h h

/-- Coordinatewise Gram duality, covering Gram matrices of arbitrary finite rank. -/
theorem gramSquare (xs : List I) (ks : List K) (h : K → I → R) (v : I → R) :
    total xs (fun i => total xs (fun j => (total ks (fun k => h k i*h k j))*v i*v j)) =
      total ks (fun k => (total xs (fun i => h k i*v i))*(total xs (fun i => h k i*v i))) := by
  have row i j : (total ks (fun k => h k i*h k j))*v i*v j =
      total ks (fun k => (h k i*v i)*(h k j*v j)) := by
    calc
      _ = (v i*v j)*total ks (fun k => h k i*h k j) := by grind
      _ = _ := by rw [←tmul]; congr 1; funext k; grind
  simp only [row]
  have inner (i : I) := tswap xs ks (fun j k => (h k i*v i)*(h k j*v j))
  simp only [inner]
  rw [tswap]
  congr 1; funext k
  simp only [tmul]
  calc
    _ = total xs (fun i => (total xs (fun j => h k j*v j))*(h k i*v i)) := by congr 1; funext i; grind
    _ = _ := by rw [tmul]
theorem gramPositive (xs : List I) (ks : List K) (h : K → I → R) (v : I → R) :
    0≤total xs (fun i => total xs (fun j => (total ks (fun k => h k i*h k j))*v i*v j)) := by
  rw [gramSquare]
  exact nonnegSum _ _ (fun _ => sqpos _)

/-- Pairwise residual paid by the diagonal in an exact rational SDP dual. -/
theorem guardResidual (r a x y : R) (lo : -a≤r) (hi : r≤a) (a0 : 0≤a) :
    0≤a*(x*x+y*y)+2*r*x*y := by
  rcases LinearOrder.le_total 0 (x*y) with pos|neg
  · have g := Ring.IsOrdered.mul_le_mul_of_nonneg_right lo pos
    have H := Ring.IsOrdered.mul_nonneg a0 (sqpos (x-y))
    have L := sum_bounds g g
    have M := IntModule.IsOrdered.add_le_left L (a*(x-y)*(x-y)+2*a*x*y)
    apply Preorder.le_trans H
    calc
      _ = -a*(x*y)+ -a*(x*y)+(a*(x-y)*(x-y)+2*a*x*y) := by grind
      _ ≤ _ := M
      _ = _ := by grind
  · have g := Ring.IsOrdered.mul_le_mul_of_nonpos_right hi neg
    have H := Ring.IsOrdered.mul_nonneg a0 (sqpos (x+y))
    have L := sum_bounds g g
    have M := IntModule.IsOrdered.add_le_left L (a*(x+y)*(x+y)-2*a*x*y)
    apply Preorder.le_trans H
    calc
      _ = a*(x*y)+a*(x*y)+(a*(x+y)*(x+y)-2*a*x*y) := by grind
      _ ≤ _ := M
      _ = _ := by grind
#print axioms gramPositive
#print axioms guardResidual
end SparseHalf.R2
