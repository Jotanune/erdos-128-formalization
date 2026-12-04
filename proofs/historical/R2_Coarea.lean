import R2_Gluing
open Lean.Grind
namespace SparseHalf.R2
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

private theorem diffpos {a b : R} (h : a ≤ b) : 0 ≤ b-a := by
  have H := IntModule.IsOrdered.add_le_left h (-a)
  calc
    (0:R) = a + -a := by grind
    _ ≤ _ := H
    _ = _ := by grind

/-- In a layer partition, the smaller endpoint is active on the shared
layers and the larger on the shared and the boundary layers. -/
theorem coarea_edge (a b inside boundary : R) (h0 : 0≤a) (hab : a≤b)
    (nested : inside=a*a) (large : inside+boundary=b*b) :
    boundary=(b-a)*(a+b) ∧ inside+boundary≤(a+b)*(a+b) := by
  have hb := Preorder.le_trans h0 hab
  have ab := Ring.IsOrdered.mul_nonneg h0 hb
  have aa := Ring.IsOrdered.mul_nonneg h0 h0
  have nn := sum_bounds aa (sum_bounds ab ab)
  have nn' : 0≤a*a+a*b+a*b := by
    calc
      (0:R) = 0+(0+0) := by grind
      _ ≤ _ := nn
      _ = _ := by grind
  have H := IntModule.IsOrdered.add_le_left nn' (b*b)
  constructor
  · grind
  · calc
      _ = 0+b*b := by grind
      _ ≤ _ := H
      _ = _ := by grind

/-- A finite layer-cake written as differences of consecutive breakpoints.
m shared increments followed by n one-endpoint increments telescope exactly. -/
def gaps (start : R) : List R → R
  | [] => 0
  | x::xs => x-start+gaps x xs
def finalLevel (start : R) : List R → R
  | [] => start
  | x::xs => finalLevel x xs
theorem gaps_total (start : R) (xs : List R) : gaps start xs=finalLevel start xs-start := by
  induction xs generalizing start with
  | nil => simp [gaps,finalLevel]; grind
  | cons i l ih => simp only [gaps,finalLevel,ih]; grind

theorem layer_edge (a b : R) (h0 : 0≤a) (hab : a≤b) (xs ys : List R)
    (lo : finalLevel 0 xs=a*a) (hi : finalLevel (a*a) ys=b*b) :
    gaps (a*a) ys=(b-a)*(a+b) ∧ gaps 0 xs+gaps (a*a) ys≤(a+b)*(a+b) := by
  apply coarea_edge a b _ _ h0 hab
  · rw [gaps_total,lo]; grind
  · rw [gaps_total,gaps_total,lo,hi]; grind

/-- Nonnegative weighted averaging selects a physical witness, including
the case where some layer increments have zero weight. -/
theorem selectLayer (xs : List V) (w cost : V → R) (T : R)
    (positive : ∀ i ∈ xs, 0<w i)
    (mass : 0 < total xs w) (budget : total xs (fun i => w i*cost i) ≤ (total xs w)*T) :
    ∃ i ∈ xs, cost i ≤ T := by
  classical
  apply Classical.byContradiction
  intro no
  have greater : ∀ i ∈ xs, T < cost i := by
    intro i hi
    rcases LinearOrder.trichotomy T (cost i) with h|h|h
    · exact h
    · exact False.elim (no ⟨i,hi,h ▸ Preorder.le_refl _⟩)
    · exact False.elim (no ⟨i,hi,Preorder.le_of_lt h⟩)
  have bound (ls : List V) (hsub : ∀ i ∈ ls, i ∈ xs) :
      (total ls w)*T ≤ total ls (fun i => w i*cost i) := by
    induction ls with
    | nil => simp [total,Semiring.zero_mul,Preorder.le_refl]
    | cons j l ih =>
      have hj := hsub j List.mem_cons_self
      have h := sum_bounds (Ring.IsOrdered.mul_le_mul_of_nonneg_left (Preorder.le_of_lt (greater j hj))
        (Preorder.le_of_lt (positive j hj))) (ih (fun i hi => hsub i (List.mem_cons_of_mem _ hi)))
      simp only [total, Semiring.right_distrib]
      exact h
  cases xs with
  | nil => exact False.elim ((Preorder.lt_irrefl _) mass)
  | cons j l =>
    have hj := greater j List.mem_cons_self
    have H := Ring.IsOrdered.mul_lt_mul_of_pos_left hj (positive j List.mem_cons_self)
    have h := bound l (fun i hi => List.mem_cons_of_mem _ hi)
    have strict := Preorder.lt_of_lt_of_le (IntModule.IsOrdered.add_lt_left H ((total l w)*T))
      (IntModule.IsOrdered.add_le_right (w j*cost j) h)
    exact False.elim ((Preorder.not_ge_of_lt strict) (by simpa only [total,Semiring.right_distrib] using budget))
#print axioms layer_edge
#print axioms selectLayer
end SparseHalf.R2
