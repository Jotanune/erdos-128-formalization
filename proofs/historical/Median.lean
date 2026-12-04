import Bridge
open Lean.Grind
namespace SparseHalf.Median
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

/-- Signed capacity away from the median, and free capacity at its level. -/
noncomputable def side (w d : V → R) (η : R) (i : V) : R := by
  classical
  exact if d i < η then -w i else if η < d i then w i else 0
noncomputable def tie (w d : V → R) (η : R) (i : V) : R := by
  classical
  exact if d i=η then w i else 0

def massPrice (vs : List V) (d x : V → R) := total vs fun i => d i*x i
noncomputable def radius (vs : List V) (w d : V → R) (η : R) :=
  total vs fun i => (d i-η)*side w d η i

private theorem shift (vs : List V) (d x : V → R) (η : R) :
    massPrice vs d x = total vs (fun i => (d i-η)*x i) + η*total vs x := by
  induction vs with
  | nil => simp [total,massPrice]; grind
  | cons i l ih => simp only [massPrice,total] at ih ⊢; grind

private theorem monoSum (vs : List V) (a b : V → R) (h : ∀ i, a i ≤ b i) :
    total vs a ≤ total vs b := by
  induction vs with
  | nil => exact Preorder.le_refl _
  | cons i l ih => exact sum_bounds (h i) ih

private theorem negCapacity {a : R} (h : 0 ≤ a) : -a ≤ a := by
  have H := IntModule.IsOrdered.add_le_left h (-a)
  apply Preorder.le_trans _ h
  calc
    -a = 0 + -a := by grind
    _ ≤ _ := H
    _ = _ := by grind

private theorem difference {a b : R} (h : a ≤ b) : 0 ≤ b-a := by
  have H := IntModule.IsOrdered.add_le_left h (-a)
  calc
    (0:R) = a + -a := by grind
    _ ≤ _ := H
    _ = _ := by grind

theorem upper (vs : List V) (w d x : V → R) (η : R)
    (center : total vs x=0) (box : ∀ i, -w i ≤ x i ∧ x i ≤ w i) :
    massPrice vs d x ≤ radius vs w d η := by
  classical
  rw [shift vs d x η,center,Semiring.mul_zero,Semiring.add_zero]
  apply monoSum
  intro i
  rcases LinearOrder.trichotomy (d i) η with low|eq|high
  · have H := IntModule.IsOrdered.add_le_left (Preorder.le_of_lt low) (-η)
    have neg : d i-η ≤ 0 := by
      calc
        _ = d i + -η := by grind
        _ ≤ _ := H
        _ = _ := by grind
    simpa [side, low] using Ring.IsOrdered.mul_le_mul_of_nonpos_left (box i).1 neg
  · have zero : d i-η=0 := by rw [eq]; grind
    simp only [zero,Semiring.zero_mul,Preorder.le_refl]
  · have hl := Preorder.not_gt_of_lt high
    simpa [side,hl,high] using
      Ring.IsOrdered.mul_le_mul_of_nonneg_left (box i).2 (difference (Preorder.le_of_lt high))

private theorem tieCoefficient {s t : R} (t0 : 0 ≤ t) (lo : -t ≤ -s) (hi : -s ≤ t) :
    ∃ k : R, (-1 ≤ k ∧ k ≤ 1) ∧ k*t = -s := by
  rcases LinearOrder.trichotomy (0:R) t with pos|e|neg
  · let k := -s*t⁻¹
    have mul : t*k = -s := by
      calc
        _ = -s*(t*t⁻¹) := by unfold k; grind
        _ = _ := by rw [Field.mul_inv_cancel (Preorder.ne_of_gt pos)]; grind
    refine ⟨k, ⟨?_,?_⟩,?_⟩
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
      calc
        _ = -t := by grind
        _ ≤ _ := lo
        _ = _ := mul.symm
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
      calc
        _ = -s := mul
        _ ≤ _ := hi
        _ = _ := by grind
    · grind
  · subst t
    have h : (0:R) ≤ -s := by simpa only [IntModule.neg_zero] using lo
    have e := PartialOrder.le_antisymm h hi
    refine ⟨1, ⟨negCapacity Ring.IsOrdered.zero_le_one,Preorder.le_refl _⟩,?_⟩
    grind
  · exact False.elim ((Preorder.not_ge_of_lt neg) t0)

/-- x=2f-w. The median inequalities express that the tie mass can balance the
two strict sides. This gives an attained maximum of twice the imbalance. -/
theorem attained (vs : List V) (w d : V → R) (η : R) (hw : ∀ i, 0 ≤ w i)
    (lo : -total vs (tie w d η) ≤ -total vs (side w d η))
    (hi : -total vs (side w d η) ≤ total vs (tie w d η)) :
    ∃ x : V → R, total vs x=0 ∧ (∀ i, -w i ≤ x i ∧ x i ≤ w i) ∧
        massPrice vs d x = radius vs w d η := by
  classical
  have t0 : 0 ≤ total vs (tie w d η) := by
    clear lo hi
    induction vs with
    | nil => exact Preorder.le_refl _
    | cons i l ih =>
      have it : 0 ≤ tie w d η i := by
        by_cases e : d i=η
        · simpa [tie,e] using hw i
        · simp [tie,e,Preorder.le_refl]
      have h := sum_bounds it ih
      simpa only [total,Semiring.zero_add] using h
  obtain ⟨k,⟨kl,kh⟩,bal⟩ := tieCoefficient t0 lo hi
  let x := jump (side w d η) (tie w d η) k
  have cx : total vs x=0 := by unfold x; rw [quota,bal]; grind
  refine ⟨x,cx,?_,?_⟩
  · intro i
    rcases LinearOrder.trichotomy (d i) η with low|eq|high
    · simp [x,jump,side,tie,low,Preorder.ne_of_lt low,Semiring.mul_zero,Semiring.add_zero,Preorder.le_refl,negCapacity (hw i)]
    · have a := Ring.IsOrdered.mul_le_mul_of_nonneg_right kl (hw i)
      have b := Ring.IsOrdered.mul_le_mul_of_nonneg_right kh (hw i)
      simp only [x,jump,side,tie,eq,Preorder.lt_irrefl,if_false,if_true,Semiring.zero_add]
      constructor
      · calc
          _ = (-1)*w i := by grind
          _ ≤ _ := a
      · calc
          _ ≤ _ := b
          _ = _ := by grind
    · simp [x,jump,side,tie,high,Preorder.not_gt_of_lt high,Preorder.ne_of_gt high,Semiring.mul_zero,Semiring.add_zero,Preorder.le_refl,negCapacity (hw i)]
  · rw [shift vs d x η,cx,Semiring.mul_zero,Semiring.add_zero]
    unfold radius
    congr 1
    funext i
    by_cases e : d i=η <;> simp [e,x,jump,tie] <;> grind
#print axioms upper
#print axioms attained
end SparseHalf.Median
