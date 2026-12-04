import Bridge
import Variation
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] {V : Type}

def price (es : List (V × V)) (w f : V → R) :=
  edgeSum es fun i j => w i*f j+f i*w j

def imbalance (es : List (V × V)) (w f : V → R) := price es w f - energy es w
def potential (es : List (V × V)) (w f : V → R) (L : R) :=
  2*L*energy es f - L*imbalance es w f - imbalance es w f*imbalance es w f

theorem complementary (es : List (V × V)) (w f : V → R) :
    energy es (fun i => w i - f i) = energy es f - imbalance es w f := by
  induction es with
  | nil => simp [energy,imbalance,price,edgeSum,total]; grind
  | cons e es ih => simp only [energy,imbalance,price,edgeSum,total] at ih ⊢; grind

theorem above_cheapest [LinearOrder R] [Ring.IsOrdered R]
    (es : List (V × V)) (w f : V → R) (L : R)
    (lo : -L ≤ imbalance es w f) (hi : imbalance es w f ≤ L) :
    2*L*energy es f ≤ potential es w f L ∨
    2*L*energy es (fun i => w i-f i) ≤ potential es w f L := by
  let y := imbalance es w f
  cases LinearOrder.le_total y 0 with
  | inl hy =>
    left
    have nonneg := IntModule.IsOrdered.add_le_left lo L
    have h : 0 ≤ L+y := by
      calc
        (0:R) = -L+L := by grind
        _ ≤ _ := nonneg
        _ = _ := by unfold y; grind
    have hn := Ring.IsOrdered.mul_nonpos_of_nonpos_of_nonneg hy h
    have H := IntModule.IsOrdered.add_le_left hn (potential es w f L)
    calc
      _ = y*(L+y)+potential es w f L := by unfold potential y; grind
      _ ≤ _ := H
      _ = _ := by grind
  | inr hy =>
    right
    have rel := IntModule.IsOrdered.add_le_left hi (-y)
    have h : 0 ≤ L-y := by
      calc
        (0:R) = imbalance es w f + -y := by unfold y; grind
        _ ≤ _ := rel
        _ = _ := by grind
    have hh := Ring.IsOrdered.mul_nonneg hy h
    have H := IntModule.IsOrdered.add_le_left hh (2*L*energy es (fun i => w i-f i))
    calc
      _ = 0+2*L*energy es (fun i => w i-f i) := by grind
      _ ≤ _ := H
      _ = _ := by rw [complementary]; unfold potential y; grind

theorem linear_price (es : List (V × V)) (w f h : V → R) (t : R) :
    imbalance es w (jump f h t) = imbalance es w f + t*price es w h := by
  induction es with
  | nil => simp [imbalance,energy,price,edgeSum,total]; grind
  | cons e es ih => simp only [imbalance,price,energy,edgeSum,total,jump] at ih ⊢; grind

theorem corrected_step (es : List (V × V)) (w f h : V → R) (a b p r L : R)
    (prob : p+r=1) (mean : p*a=r*b) :
    p*potential es w (jump f h a) L + r*potential es w (jump f h (-b)) L =
    potential es w f L + a*b*(2*L*energy es h-price es w h*price es w h) := by
  have E := ito es f h a b p r prob mean
  have var : p*a*a+r*b*b=a*b := by
    calc
      _ = r*b*a+p*a*b := by rw [← mean]
      _ = (p+r)*(a*b) := by grind
      _ = _ := by rw [prob]; grind
  unfold potential
  rw [linear_price,linear_price]
  let y := imbalance es w f
  let d := price es w h
  have quad : p*((y+a*d)*(y+a*d))+r*((y-b*d)*(y-b*d)) = y*y+a*b*d*d := by
    calc
      _ = (p+r)*(y*y)+2*y*d*(p*a-r*b)+(p*a*a+r*b*b)*(d*d) := by grind
      _ = _ := by rw [var,prob,mean]; grind
  have lin : p*(y+a*d)+r*(y-b*d)= y := by
    calc
      _ = (p+r)*y+(p*a-r*b)*d := by grind
      _ = _ := by rw [prob,mean]; grind
  unfold y d at quad lin
  grind

/-- An independent residual has no quadratic discount; if the outside price
is constant there, the correction is also zero for any centered direction. -/
theorem flat_cost (L e d : R) (he : e=0) (hd : d=0) : 2*L*e-d*d=0 := by
  rw [he,hd]; grind

#print axioms corrected_step
#print axioms above_cheapest
end SparseHalf
