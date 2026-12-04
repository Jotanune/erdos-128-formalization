import R2_ScaledShore
open Lean.Grind
namespace SparseHalf.R3
open R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}
def join (b r : V → R) (k : R) := fun i => k*b i+r i

theorem joinEnergy (es : List (V × V)) (b r : V → R) (k : R) :
    energy es (join b r k) = k*k*energy es b+energy es r+k*price es b r := by
  unfold join
  rw [crossExpansion,scale_energy,linearCross]

theorem halfCrossIdentity (es : List (V × V)) (b c r : V → R) (k : R) :
    energy es (join b r k)+energy es (join b (fun i => c i-r i) k)=
    2*k*k*energy es b+energy es r+energy es (fun i => c i-r i)+k*price es b c := by
  rw [joinEnergy,joinEnergy]
  have add : price es b r+price es b (fun i => c i-r i)=price es b c := by
    induction es with
    | nil => simp [price,edgeSum,total]; grind
    | cons p l ih => simp only [price,edgeSum,total] at ih ⊢; grind
  grind

theorem halfCross (vs : List V) (es : List (V × V)) (w b c r : V → R) (k : R)
    (room : ∀ i, 0≤k*b i ∧ k*b i+c i≤w i) (res : ∀ i, 0≤r i ∧ r i≤c i)
    (cap : 2*k*total vs b+total vs c=1) (half : total vs r+total vs r=total vs c) :
    ∃ f : V → R, 2*total vs f=1 ∧ (∀ i, 0≤f i ∧ f i≤w i) ∧
       2*energy es f ≤ 2*k*k*energy es b+energy es r+energy es (fun i => c i-r i)+k*price es b c := by
  let rc := fun i => c i-r i
  have bal : total vs rc=total vs c-total vs r := by
    clear cap half
    induction vs with
    | nil => simp [total]; grind
    | cons i l ih => simp only [total,rc] at ih ⊢; grind
  have valid (x : V → R) (hx : ∀ i, 0≤x i ∧ x i≤c i) (mx : total vs x=total vs r) :
      2*total vs (join b x k)=1 ∧ (∀ i, 0≤join b x k i ∧ join b x k i≤w i) := by
    have e : join b x k=jump x b k := by funext i; simp [join,jump];grind
    constructor
    · rw [e,quota,mx]; grind
    · intro i
      have low := sum_bounds (room i).1 (hx i).1
      have high := IntModule.IsOrdered.add_le_right (k*b i) (hx i).2
      exact ⟨by simpa only [Semiring.zero_add,join] using low,Preorder.le_trans high (room i).2⟩
  have other (i : V) : 0≤rc i ∧ rc i≤c i := by
    have a := IntModule.IsOrdered.add_le_left (res i).2 (-r i)
    have h := IntModule.IsOrdered.add_le_left (res i).1 (c i-r i)
    constructor
    · calc
        (0:R) = r i+ -r i := by grind
        _ ≤ c i+ -r i := a
        _ = rc i := by unfold rc;grind
    · calc
        rc i = 0+(c i-r i) := by unfold rc;grind
        _ ≤ r i+(c i-r i) := h
        _ = c i := by grind
  have h := halfCrossIdentity es b c r k
  rcases LinearOrder.le_total (energy es (join b r k)) (energy es (join b rc k)) with le|le
  · have H := IntModule.IsOrdered.add_le_right (energy es (join b r k)) le
    refine ⟨_,(valid r res rfl).1,(valid r res rfl).2,?_⟩
    calc
      _ = energy es (join b r k)+energy es (join b r k) := by grind
      _ ≤ _ := H
      _ = _ := h
  · have H := IntModule.IsOrdered.add_le_left le (energy es (join b rc k))
    have v := valid rc other (by grind)
    refine ⟨_,v.1,v.2,?_⟩
    calc
      _ = energy es (join b rc k)+energy es (join b rc k) := by grind
      _ ≤ _ := H
      _ = _ := h

open Std.Internal in
theorem mtfBudget :
    (49/2000:Rat)*(8/18)*(8/18)+(5/6)*(5/6)*(1/81)+(5/6)*(2/81)/2=8639/364500 ∧
    (8639/364500:Rat)<3/125 := by decide
#print axioms halfCross
end SparseHalf.R3
