import Foundations
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

/-- Select an actual index attaining the minimum on a nonempty finite list. -/
noncomputable def bottleneck (r : V → R) (i : V) : List V → V
  | [] => i
  | j :: l => by
    classical
    exact if r i ≤ r (bottleneck r j l) then i else bottleneck r j l

theorem bottleneck_min (r : V → R) (i : V) (l : List V) :
    bottleneck r i l ∈ i::l ∧ ∀ j ∈ i::l, r (bottleneck r i l) ≤ r j := by
  classical
  induction l generalizing i with
  | nil => simp [bottleneck,Preorder.le_refl]
  | cons j l ih =>
    obtain ⟨mem,lower⟩ := ih j
    by_cases h : r i ≤ r (bottleneck r j l)
    · simp only [bottleneck,if_pos h]
      refine ⟨List.mem_cons_self,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with e|tail
      · subst k; exact Preorder.le_refl _
      · exact Preorder.le_trans h (lower k tail)
    · simp only [bottleneck,if_neg h]
      refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with e|tail
      · subst k; exact (LinearOrder.le_total _ _).resolve_left h
      · exact lower k tail

/-- For increasing coordinates r*h=w-f, for decreasing ones r*h=-f.
These are the two quotient formulas without division. Zero velocities are fixed. -/
theorem directional_slacks (w f h r : V → R) (a : R) (a0 : 0 ≤ a)
    (box : ∀ i, 0 ≤ f i ∧ f i ≤ w i)
    (room : ∀ i, h i ≠ 0 → a ≤ r i)
    (upper : ∀ i, 0 < h i → r i*h i=w i-f i)
    (lower : ∀ i, h i < 0 → r i*h i= -f i) :
    ∀ i, -f i ≤ a*h i ∧ a*h i ≤ w i-f i := by
  intro i
  obtain ⟨fl,fu⟩ := box i
  have negf : -f i ≤ 0 := by
    have H := IntModule.IsOrdered.add_le_left fl (-f i)
    calc
      _ = 0+ -f i := by grind
      _ ≤ _ := H
      _ = _ := by grind
  have gap : 0 ≤ w i-f i := by
    have H := IntModule.IsOrdered.add_le_left fu (-f i)
    calc
      (0:R) = f i+ -f i := by grind
      _ ≤ _ := H
      _ = _ := by grind
  rcases LinearOrder.trichotomy (0:R) (h i) with pos|zero|neg
  · have hh := Ring.IsOrdered.mul_le_mul_of_nonneg_right
      (room i (Preorder.ne_of_gt pos)) (Preorder.le_of_lt pos)
    rw [upper i pos] at hh
    exact ⟨Preorder.le_trans negf (Ring.IsOrdered.mul_nonneg a0 (Preorder.le_of_lt pos)),hh⟩
  · rw [← zero, Semiring.mul_zero]; exact ⟨negf,gap⟩
  · have hh := Ring.IsOrdered.mul_le_mul_of_nonpos_right
      (room i (Preorder.ne_of_lt neg)) (Preorder.le_of_lt neg)
    rw [lower i neg] at hh
    exact ⟨hh,Preorder.le_trans (Ring.IsOrdered.mul_nonpos_of_nonneg_of_nonpos a0
      (Preorder.le_of_lt neg)) gap⟩

theorem freezes (x w v a : R) (hit : a*v=w-x ∨ a*v= -x) :
    x+a*v=w ∨ x+a*v=0 := by rcases hit with h|h <;> grind

#print axioms bottleneck_min
#print axioms directional_slacks
end SparseHalf
