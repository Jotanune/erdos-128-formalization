import R2_Gluing
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

/-- Cut indicators are feasible rank one Gram matrices. Each monochrome edge costs twice its weight. -/
theorem rankOneCut (es : List (V × V)) (w : V → R) (pos : V → Bool) :
    edgeSum es (fun i j => w i*w j*(1+(if pos i then (1:R) else -1)*(if pos j then 1 else -1))) =
      2*edgeSum es (fun i j => if pos i=pos j then w i*w j else 0) := by
  induction es with
  | nil => simp [edgeSum,total]; grind
  | cons p l ih =>
    cases h : pos p.1 <;> cases k : pos p.2 <;> simp only [edgeSum,total,h,k] at ih ⊢ <;> simp_all <;> grind

/-- Gram extension by one private orthogonal coordinate at each site.
On distinct sites, its inner product is g i * g j. -/
theorem privateGramEnergy (es : List (V × V)) (w g : V → R) (k : R) (hk : k+k=1) :
    edgeSum es (fun i j => w i*w j*(1+g i*g j)) =
    2*(energy es (fun i => k*w i*(1+g i))+energy es (fun i => k*w i*(1-g i))) := by
  have kk : 4*k*k=1 := by
    calc
      _ = (k+k)*(k+k) := by grind
      _ = _ := by rw [hk]; grind
  induction es with
  | nil => simp [energy,edgeSum,total]; grind
  | cons p l ih =>
    have row : w p.1*w p.2*(1+g p.1*g p.2) =
      2*((k*w p.1*(1+g p.1))*(k*w p.2*(1+g p.2))+(k*w p.1*(1-g p.1))*(k*w p.2*(1-g p.2))) := by
      calc
        _ = (4*k*k)*(w p.1*w p.2*(1+g p.1*g p.2)) := by rw [kk]; grind
        _ = _ := by grind
    simp only [energy,edgeSum,total] at ih ⊢
    grind

/-- Rational parametrization of the unit circle, using denominator-cleared coordinates. -/
private theorem pair (u v : R) : (u*u)*(v*v)=(u*v)*(u*v) := by grind

theorem unitCircle (a X Y : R) (hx : (1+a*a)*X=1-a*a) (hy : (1+a*a)*Y=2*a)
    (inv : (1+a*a)≠0) : X*X+Y*Y=1 := by
  let d := 1+a*a
  have eq : d*d*(X*X+Y*Y)=d*d := by
    calc
      _ = ((1+a*a)*X)*((1+a*a)*X)+((1+a*a)*Y)*((1+a*a)*Y) := by unfold d; grind
      _ = _ := by rw [hx,hy]; unfold d; grind
  have cancel := Field.inv_mul_cancel inv
  calc
    _ = ((d⁻¹*d)*(d⁻¹*d))*(X*X+Y*Y) := by unfold d; rw [cancel]; grind
    _ = (d⁻¹*d⁻¹)*(d*d*(X*X+Y*Y)) := by grind
    _ = (d⁻¹*d)*(d⁻¹*d) := by
      rw [eq]
      exact pair d⁻¹ d
    _ = _ := by unfold d; rw [cancel]; grind

/-- Chord identity in differences. After division by the two positive denominators,
the squared chord length is 4*(a-b)^2/((1+a*a)*(1+b*b)). -/
theorem chord (a b : R) :
    ((1-a*a)*(1+b*b)-(1-b*b)*(1+a*a))^2 + (2*a*(1+b*b)-2*b*(1+a*a))^2 =
      4*(a-b)^2*((1+a*a)*(1+b*b)) := by grind

/-- If every successive sign differs, an even path returns to its first sign. -/
theorem evenPath (b : Nat → Bool) (k : Nat) (flip : ∀ i, i<2*k → b (i+1)= !b i) : b (2*k)=b 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun i hi => flip i (by omega))
    have f := flip (2*k) (by omega)
    have g := flip (2*k+1) (by omega)
    have eq : 2*(k+1)=2*k+1+1 := by omega
    rw [eq,g,f,Bool.not_not,h]

theorem oddCycleUncut (b : Nat → Bool) (k : Nat) :
    b (2*k)=b 0 ∨ ∃ i, i<2*k ∧ b (i+1)=b i := by
  classical
  by_cases e : ∃ i, i<2*k ∧ b (i+1)=b i
  · exact Or.inr e
  · left; apply evenPath; intro i hi
    have ne : b (i+1)≠b i := fun h => e ⟨i,hi,h⟩
    cases a : b (i+1) <;> cases c : b i <;> simp_all

/-- If k*n²*q ≤ 4 and n²*uncut ≥ 1, any putative nonnegative factor C fails at k>4C. -/
theorem noFactor (k N q u C : R) (nk : 0<k*N) (C0 : 0≤C)
    (budget : k*N*q≤4) (parity : 1≤N*u) (huge : 4*C<k) (k0 : 0≤k) : C*q<u := by
  have a := Ring.IsOrdered.mul_le_mul_of_nonneg_right budget C0
  have b := Ring.IsOrdered.mul_le_mul_of_nonneg_left parity k0
  have h := Preorder.lt_of_le_of_lt a (Preorder.lt_of_lt_of_le huge (by simpa only [Semiring.mul_one] using b))
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left nk).mp
  calc
    _ = k*N*q*C := by grind
    _ < _ := h
    _ = _ := by grind
#print axioms privateGramEnergy
#print axioms chord
#print axioms oddCycleUncut
#print axioms noFactor
end SparseHalf.R2
