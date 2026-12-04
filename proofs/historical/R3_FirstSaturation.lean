import R3_GluingHalfCross
open Lean.Grind
namespace SparseHalf.R3
variable {R : Type} [Field R] {V : Type}
theorem firstEnergy (es : List (V × V)) (w d f : V → R) (sat : ∀ i, 2*f i=w i+d i) :
    4*energy es f=energy es w+energy es d+price es w d := by
  induction es with
  | nil => simp [energy,price,edgeSum,total];grind
  | cons p l ih =>
    have h := sat p.1
    have k := sat p.2
    simp only [energy,price,edgeSum,total] at ih ⊢
    grind

theorem firstImbalance (es : List (V × V)) (w d f : V → R) (sat : ∀ i, 2*f i=w i+d i) :
    2*imbalance es w f=price es w d := by
  induction es with
  | nil => simp [imbalance,energy,price,edgeSum,total];grind
  | cons p l ih =>
    have h := sat p.1
    have k := sat p.2
    simp only [imbalance,energy,price,edgeSum,total] at ih ⊢
    grind

/-- Potential is scaled by 2L in the original modules. -/
theorem firstCorrected (es : List (V × V)) (w d f : V → R) (L : R) (sat : ∀ i, 2*f i=w i+d i) :
    4*potential es w f L=2*L*(energy es w+energy es d)-price es w d*price es w d := by
  have h := firstEnergy es w d f sat
  have y := firstImbalance es w d f sat
  unfold potential
  grind

theorem greedyChain [LinearOrder R] (p : Nat → R) (n : Nat) (dec : ∀ k, k<n → p (k+1)≤p k) :
    p n≤p 0 := by
  induction n with
  | zero => exact Preorder.le_refl _
  | succ n ih => exact Preorder.le_trans (dec n (by omega)) (ih (fun k hk => dec k (by omega)))
#print axioms firstCorrected
end SparseHalf.R3
