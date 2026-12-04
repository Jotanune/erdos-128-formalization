import R2_Gluing
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}
theorem linearCross (es : List (V × V)) (b r : V → R) (k : R) :
    price es (fun i => k*b i) r=k*price es b r := by
  induction es with
  | nil => simp [price,edgeSum,total]; grind
  | cons p l ih => simp only [price,edgeSum,total] at ih ⊢; grind

theorem monoCross (es : List (V × V)) (b r c : V → R) (h : ∀ i, r i≤c i)
    (b0 : ∀ i, 0≤b i) : price es b r ≤ price es b c := by
  induction es with
  | nil => exact Preorder.le_refl _
  | cons p l ih => exact sum_bounds (sum_bounds
      (Ring.IsOrdered.mul_le_mul_of_nonneg_left (h _) (b0 _))
      (Ring.IsOrdered.mul_le_mul_of_nonneg_right (h _) (b0 _))) ih

theorem scaledShore (vs : List V) (es : List (V × V)) (w a b c r : V → R) (s k : R)
    (split : ∀ i, w i=a i+c i) (nonB : ∀ i, 0≤b i) (shore : ∀ i, b i≤a i)
    (res : ∀ i, 0≤r i ∧ r i≤c i) (kr : 0≤k ∧ k≤1) (balanceS : 2*k*total vs b=s)
    (balanceR : 2*total vs r=1-s) :
    ∃ f : V → R, 2*total vs f=1 ∧ (∀ i, 0≤f i ∧ f i≤w i) ∧
        energy es f ≤ k*k*energy es b+energy es r+k*price es b c := by
  let x := fun i => k*b i
  refine ⟨fun i => x i+r i,?_,?_,?_⟩
  · have eq : (fun i => x i+r i) = jump r b k := by funext i; unfold x jump; grind
    rw [eq,quota]; grind
  · intro i
    have low := sum_bounds (Ring.IsOrdered.mul_nonneg kr.1 (nonB i)) (res i).1
    have xb : x i≤b i := by
      simpa only [x,Semiring.one_mul] using Ring.IsOrdered.mul_le_mul_of_nonneg_right kr.2 (nonB i)
    rw [split]
    exact ⟨by simpa only [Semiring.zero_add,x] using low,
      sum_bounds (Preorder.le_trans xb (shore i)) (res i).2⟩
  · rw [crossExpansion]; unfold x
    rw [scale_energy,linearCross]
    exact IntModule.IsOrdered.add_le_right _ (Ring.IsOrdered.mul_le_mul_of_nonneg_left
      (monoCross es b r c (fun i => (res i).2) nonB) kr.1)
#print axioms scaledShore
end SparseHalf.R2
