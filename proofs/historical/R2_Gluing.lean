import Complement
import Physical
import Std.Internal.Rat
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

private theorem sumMono (xs : List V) (x y : V → R) (h : ∀ i, x i ≤ y i) :
    total xs x ≤ total xs y := by
  induction xs with
  | nil => exact Preorder.le_refl _
  | cons i l ih => exact sum_bounds (h i) ih

private theorem productMono {a b c d : R} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ab : a ≤ b) (cd : c ≤ d) : a*c ≤ b*d :=
  Preorder.le_trans (Ring.IsOrdered.mul_le_mul_of_nonneg_left cd ha)
    (Ring.IsOrdered.mul_le_mul_of_nonneg_right ab hd)

theorem crossExpansion (es : List (V × V)) (x y : V → R) :
    energy es (fun i => x i+y i)=energy es x+energy es y+price es x y := by
  induction es with
  | nil => simp [energy,price,edgeSum,total]; grind
  | cons p l ih => simp only [energy,price,edgeSum,total] at ih ⊢; grind

/-- b is either sign shore of the swept set with enough mass. r is a
physical half on the complement, in the original mass units. -/
theorem glue (vs : List V) (es : List (V × V)) (w a b c r : V → R) (s k : R)
    (split : ∀ i, w i=a i+c i) (nonB : ∀ i, 0≤b i) (shore : ∀ i, b i≤a i)
    (res : ∀ i, 0≤r i ∧ r i≤c i)
    (kr : 0≤k ∧ k≤1) (balanceS : 2*k*total vs b=s)
    (balanceR : 2*total vs r=1-s) :
    ∃ f : V → R, 2*total vs f=1 ∧ (∀ i, 0≤f i ∧ f i≤w i) ∧
        energy es f ≤ energy es b+energy es r+price es a c := by
  let x := fun i => k*b i
  have x0 i : 0≤x i := Ring.IsOrdered.mul_nonneg kr.1 (nonB i)
  have xb i : x i≤b i := by
    simpa [x,Semiring.one_mul] using Ring.IsOrdered.mul_le_mul_of_nonneg_right kr.2 (nonB i)
  have xa i := Preorder.le_trans (xb i) (shore i)
  have c0 i := Preorder.le_trans (res i).1 (res i).2
  have a0 i := Preorder.le_trans (nonB i) (shore i)
  have xe : energy es x ≤ energy es b := by
    apply sumMono
    intro p; exact productMono (x0 _) (nonB _) (xb _) (xb _)
  have cross : price es x r ≤ price es a c := by
    apply sumMono
    intro p
    exact sum_bounds (productMono (x0 _) (c0 _) (xa _) (res _).2)
      (productMono (res _).1 (a0 _) (res _).2 (xa _))
  refine ⟨fun i => x i+r i,?_,?_,?_⟩
  · have eq : (fun i => x i+r i) = jump r b k := by funext i; unfold x jump; grind
    rw [eq,quota]; grind
  · intro i
    have low := sum_bounds (x0 i) (res i).1
    exact ⟨by simpa [Semiring.zero_add] using low, by rw [split]; exact sum_bounds (xa i) (res i).2⟩
  · rw [crossExpansion]
    exact sum_bounds (IntModule.IsOrdered.add_le_left xe (energy es r)) cross

theorem shoreScale (s b : R) (hs : 0≤s) (hb : 0<b) (heavy : s≤2*b) :
    ∃ k : R, (0≤k ∧ k≤1) ∧ 2*k*b=s := by
  have two : (0:R)<2 := by
    have h := IntModule.IsOrdered.add_lt_left (Ring.IsOrdered.zero_lt_one (R:=R)) 1
    apply Preorder.lt_trans Ring.IsOrdered.zero_lt_one
    simpa [Semiring.zero_add] using (show (0:R)+1<2 from (by
      calc
        (0:R)+1 < 1+1 := h
        _ = _ := by grind))
  have pos := Ring.IsOrdered.mul_pos two hb
  let k := s*(2*b)⁻¹
  have eq : (2*b)*k=s := by
    calc
      _ = s*((2*b)*(2*b)⁻¹) := by unfold k; grind
      _ = _ := by rw [Field.mul_inv_cancel (Preorder.ne_of_gt pos)]; grind
  refine ⟨k,⟨Ring.IsOrdered.mul_nonneg hs (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr pos)),?_⟩,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
    simpa only [eq,Semiring.mul_one] using heavy
  · grind

/-- Given a residual certificate with coefficient T, use a lower bound on
the swept mass. Products are kept in the original energy normalization. -/
theorem regime (e bad cut er T q m cap target : R)
    (glued : e≤bad+er+cut) (res : er≤T*(q*q)) (nq : 0≤q)
    (qr : q≤m) (T0 : 0≤T) (sum : bad+cut≤cap) (pay : T*(m*m)+cap≤target) : e≤target := by
  have hm := Preorder.le_trans nq qr
  have sq := productMono nq hm qr qr
  have r := Preorder.le_trans res (Ring.IsOrdered.mul_le_mul_of_nonneg_left sq T0)
  apply Preorder.le_trans glued
  calc
    _ = er+(bad+cut) := by grind
    _ ≤ _ := Preorder.le_trans (sum_bounds r sum) pay

open Std.Internal in
theorem thresholds :
    (49/2000:Rat)*(4/5)*(4/5)+27/6250=1/50 ∧
    (49/2000:Rat)*(9/10)*(9/10)+1/250=4769/200000 ∧
    (4769/200000:Rat)<3/125 ∧ (4/5:Rat)*(4/5)/50=8/625 := by decide
#print axioms glue
#print axioms shoreScale
#print axioms regime
end SparseHalf.R2
