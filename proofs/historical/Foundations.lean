import Init
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] {V : Type}

def total (xs : List V) (f : V → R) : R :=
  match xs with
  | [] => 0
  | i :: is => f i + total is f

def edgeSum (es : List (V × V)) (k : V → V → R) : R :=
  total es fun e => k e.1 e.2

def energy (es : List (V × V)) (f : V → R) := edgeSum es (fun i j => f i * f j)
def jump (f h : V → R) (a : R) (i : V) := f i + a * h i

theorem quota (vs : List V) (f h : V → R) (t : R) :
    total vs (jump f h t) = total vs f + t * total vs h := by
  induction vs with
  | nil => simp [total]; grind
  | cons i vs ih => simp only [total, ih, jump]; grind

/-- Box membership of a step is expressed by the coordinate slacks.
These are exactly the inequalities defining the two maximal step lengths. -/
theorem admissible [LinearOrder R] [Ring.IsOrdered R]
    (vs : List V) (w f h : V → R) (half t : R)
    (hf : total vs f = half) (hc : total vs h = 0)
    (lo : ∀ i, -f i ≤ t*h i) (hi : ∀ i, t*h i ≤ w i-f i) :
    total vs (jump f h t) = half ∧ ∀ i, 0 ≤ jump f h t i ∧ jump f h t i ≤ w i := by
  constructor
  · rw [quota, hf, hc]; grind
  · intro i; specialize lo i; specialize hi i; unfold jump
    have hl := IntModule.IsOrdered.add_le_left lo (f i)
    have hh := IntModule.IsOrdered.add_le_left hi (f i)
    constructor
    · calc
        (0:R) = -f i + f i := by grind
        _ ≤ _ := hl
        _ = _ := by grind
    · calc
        _ = t*h i + f i := by grind
        _ ≤ _ := hh
        _ = _ := by grind

/-- Division-free identity, with one copy per unordered edge.
Use p=b/(a+b), r=a/(a+b). -/
theorem ito (es : List (V × V)) (f h : V → R) (a b p r : R)
    (mass : p+r=1) (mean : p*a=r*b) :
    p * energy es (jump f h a) + r * energy es (jump f h (-b)) =
    energy es f + a*b*energy es h := by
  have ha : p*a*a + r*b*b = a*b := by
    calc
      _ = r*b*a + p*a*b := by rw [← mean]
      _ = (p+r)*(a*b) := by grind
      _ = _ := by rw [mass]; grind
  induction es with
  | nil => simp [energy, edgeSum, total]; grind
  | cons e es ih =>
    have cross : p*(f e.1+a*h e.1)*(f e.2+a*h e.2) +
        r*(f e.1-b*h e.1)*(f e.2-b*h e.2) =
        f e.1*f e.2+a*b*h e.1*h e.2 := by
      calc
        _ = (p+r)*(f e.1*f e.2) + (p*a-r*b)*(f e.1*h e.2+h e.1*f e.2) +
            (p*a*a+r*b*b)*(h e.1*h e.2) := by grind
        _ = _ := by rw [ha, mass, mean]; grind
    change p * (jump f h a e.1 * jump f h a e.2 + _) +
      r * (jump f h (-b) e.1 * jump f h (-b) e.2 + _) = _ + _ + a*b*(_+_)
    unfold jump
    change p * ((f e.1+a*h e.1)*(f e.2+a*h e.2)+energy es (jump f h a)) +
      r * ((f e.1+ -b*h e.1)*(f e.2+ -b*h e.2)+energy es (jump f h (-b))) =
      f e.1*f e.2+energy es f+a*b*(h e.1*h e.2+energy es h)
    grind

theorem jump_law (a b : R) (h : a+b ≠ 0) :
    b/(a+b) + a/(a+b) = 1 ∧ b/(a+b)*a = a/(a+b)*b := by
  have h' := Field.mul_inv_cancel h
  simp only [Field.div_eq_mul_inv]
  constructor <;> grind

def signless (es : List (V × V)) (w g : V → R) :=
  edgeSum es fun i j => w i*w j*((g i+g j)*(g i+g j))

def defect (es : List (V × V)) (w g : V → R) :=
  edgeSum es fun i j => w i*w j*((1-g i*g i)+(1-g j*g j))

/-- The vertex sum of weighted degree times the deficit, unfolded over endpoints. -/
theorem energy_pair (es : List (V × V)) (w g : V → R) (k : R) (hk : k+k=1) :
    4 * (energy es (fun i => k*w i*(1+g i)) + energy es (fun i => k*w i*(1-g i))) =
      signless es w g + defect es w g := by
  have h : 4*k*k=1 := by
    calc
      _ = (k+k)*(k+k) := by grind
      _ = _ := by rw [hk]; grind
  induction es with
  | nil => simp [energy, signless, defect, edgeSum, total]; grind
  | cons e es ih =>
    simp only [energy, signless, defect, edgeSum, total] at ih ⊢
    grind

/-- Squared form of the pointwise 1-Lipschitz hypothesis on the real line. -/
theorem contract [LinearOrder R] [Ring.IsOrdered R]
    (es : List (V × V)) (w z : V → R) (hw : ∀ i, 0 ≤ w i) (t : R) (φ : R → R)
    (odd : ∀ x, φ (-x) = -φ x)
    (lip : ∀ x y, (φ x-φ y)*(φ x-φ y) ≤ (x-y)*(x-y)) :
    signless es w (fun i => φ (t*z i)) ≤ t*t*signless es w z := by
  induction es with
  | nil => simp [signless, edgeSum, total, Semiring.mul_zero, Preorder.le_refl]
  | cons e es ih =>
    have row := lip (t*z e.1) (-(t*z e.2))
    rw [odd] at row
    have scaled := Ring.IsOrdered.mul_le_mul_of_nonneg_left row
      (Ring.IsOrdered.mul_nonneg (hw e.1) (hw e.2))
    have row' : w e.1*w e.2*((φ (t*z e.1)+φ (t*z e.2))*(φ (t*z e.1)+φ (t*z e.2))) ≤
        t*t*(w e.1*w e.2*((z e.1+z e.2)*(z e.1+z e.2))) := by
      calc
        _ = w e.1*w e.2*((φ (t*z e.1)- -φ (t*z e.2))*(φ (t*z e.1)- -φ (t*z e.2))) := by grind
        _ ≤ _ := scaled
        _ = _ := by grind
    have combined := Preorder.le_trans
      (IntModule.IsOrdered.add_le_left row' (signless es w (fun i => φ (t*z i))))
      (IntModule.IsOrdered.add_le_right _ ih)
    simp only [signless,edgeSum,total] at combined ⊢
    calc
      _ ≤ _ := combined
      _ = _ := by grind

#print axioms ito
#print axioms admissible
#print axioms contract
#print axioms energy_pair
end SparseHalf
