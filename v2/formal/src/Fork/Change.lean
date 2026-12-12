import Fork.Moments

/- The second quadratic basis consists of polarized mass products
and edge observables. The projection uses a rectangular change of
coordinates, retaining both orders of every cross term. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host
set_option maxHeartbeats 1500000

def transform (m n : ℕ) (Q : Grid) (B : ℕ → Row) :=
  let T := build m n fun i j => totalInt (fun k => Q i k*atI (B k) j) m
  build n n fun i j => totalInt (fun k => atI (B k) i*atM T k j) m

noncomputable section

theorem transform_eval (m n : ℕ) (Q : Grid) (B : ℕ → Row) (f : Vec) :
    form n f (atM (transform m n Q B)) =
      form m (fun i => eval n f (B i)) Q := by
  let T := build m n fun i j => totalInt (fun k => Q i k*atI (B k) j) m
  have act (i) (hi : i<m) :
      ∑ j ∈ Finset.range n,f j*(atM T i j:ℝ) =
        ∑ k ∈ Finset.range m,eval n f (B k)*(Q i k:ℝ) := by
    have e (j) (hj : j<n) :
        (atM T i j:ℝ) = ∑ k ∈ Finset.range m,(Q i k:ℝ)*(atI (B k) j:ℝ) := by
      unfold T
      rw [at_build _ hi hj,total_cast]
      simp only [Int.cast_mul]
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun z => f j*z) (e j (Finset.mem_range.mp hj)))]
    simp only [Finset.mul_sum,eval,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have one (i) (hi : i<n) :
      (∑ j ∈ Finset.range n, f i*f j*(atM (transform m n Q B) i j:ℝ)) =
      ∑ k ∈ Finset.range m, (f i*(atI (B k) i:ℝ))*
         (∑ l ∈ Finset.range m,eval n f (B l)*(Q k l:ℝ)) := by
    calc
      _ = ∑ j ∈ Finset.range n,∑ k ∈ Finset.range m,
          f i*(atI (B k) i:ℝ)*(f j*(atM T k j:ℝ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [transform,at_build _ hi (Finset.mem_range.mp hj),total_cast,Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Int.cast_mul]
        change _*( _ * (atM T k j:ℝ))=_
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_sum,act k (Finset.mem_range.mp hk)]
  rw [form,Finset.sum_congr rfl (fun i hi => one i (Finset.mem_range.mp hi)),Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul]
  change eval n f (B k)*_ = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem form_square (m : ℕ) (Q : Grid) (f : Vec) (z : ℝ) :
    form m (fun i => z*f i) Q = z^2*form m f Q := by
  simp only [form,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.transform_eval
