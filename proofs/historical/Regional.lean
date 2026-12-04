import Window
open Lean.Grind
namespace SparseHalf.Regional
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R] {V : Type}

private theorem nat_nonneg (n : Nat) : (0:R) ≤ OfNat.ofNat n := by
  induction n with
  | zero => exact Preorder.le_refl _
  | succ n ih =>
    rw [Semiring.ofNat_succ]
    simpa [Semiring.zero_add] using sum_bounds ih (Ring.IsOrdered.zero_le_one (R:=R))

private theorem nat_pos (n : Nat) : (0:R) < OfNat.ofNat (n+1) := by
  rw [Semiring.ofNat_succ]
  have h := IntModule.IsOrdered.add_le_left (nat_nonneg (R:=R) n) 1
  exact Preorder.lt_of_lt_of_le Ring.IsOrdered.zero_lt_one (by simpa [Semiring.zero_add] using h)

private theorem slack {a b : R} (h : a ≤ b) : 0 ≤ b-a := by
  have H := IntModule.IsOrdered.add_le_left h (-a)
  calc
    (0:R) = a + -a := by grind
    _ ≤ _ := H
    _ = _ := by grind

private theorem fromSlack {a b : R} (h : 0 ≤ b-a) : a ≤ b := by
  have H := IntModule.IsOrdered.add_le_left h a
  calc
    _ = 0+a := by grind
    _ ≤ _ := H
    _ = _ := by grind

private theorem addNonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  simpa [Semiring.zero_add] using sum_bounds ha hb

private theorem onePlus {m : R} (h : 0 ≤ m) : 0 < 1+m := by
  have k := IntModule.IsOrdered.add_le_right (1:R) h
  exact Preorder.lt_of_lt_of_le Ring.IsOrdered.zero_lt_one (by simpa [Semiring.add_zero] using k)

/-- The sign change u ↦ -u is taken before applying this statement, so the
oriented mean is nonnegative. The input q is the signless energy of u. -/
private theorem select (vs : List V) (es : List (V × V)) (w u : V → R) (m : R)
    (mass : total vs w=1) (mean : total vs (fun i => w i*u i)=m)
    (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m) :
    ∃ f : V → R, (total vs f + total vs f=1) ∧ (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
        8*(1+m)*(1+m)*energy es f ≤ signless es w u + defect es w u + 4*m*energy es w := by
  have hp := Ring.IsOrdered.mul_pos (nat_pos (R:=R) 1) (onePlus hm)
  exact repair_physical vs es w u m (2*(1+m))⁻¹ mass mean hu hw hm
    (Field.inv_mul_cancel (Preorder.ne_of_gt hp)) (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hp))

theorem ccz_half (vs : List V) (es : List (V × V)) (w u : V → R) (m : R)
    (mass : total vs w=1) (mean : total vs (fun i => w i*u i)=m)
    (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m)
    (mode : 50*signless es w u ≤ 7) (small : 50*defect es w u ≤ 1)
    (density : 20000*energy es w ≤ 3197) (center : 20*m ≤ 1) :
    ∃ f : V → R, (total vs f+total vs f=1) ∧ (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
      98000*energy es f ≤ 2133 := by
  obtain ⟨f,quota,box,pay⟩ := select vs es w u m mass mean hu hw hm
  refine ⟨f,quota,box,?_⟩
  have c := slack center
  have A := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 490000000) (slack pay)
  have B := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 9800000) (slack mode)
  have C := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 9800000) (slack small)
  have D := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 98000) (Ring.IsOrdered.mul_nonneg hm (slack density))
  have F := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 6706700) c
  have G := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 213300) (Ring.IsOrdered.mul_nonneg c c)
  have all := addNonneg A (addNonneg B (addNonneg C (addNonneg D (addNonneg F G))))
  have scaled : 0 ≤ (40000*(1+m)*(1+m))*(2133-98000*energy es f) := by
    calc
      (0:R) ≤ _ := all
      _ = _ := by grind
  have pos := Ring.IsOrdered.mul_pos (Ring.IsOrdered.mul_pos (nat_pos (R:=R) 39999) (onePlus hm)) (onePlus hm)
  apply fromSlack
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  simpa [Semiring.mul_zero] using scaled

#print axioms ccz_half
theorem bclnv_half (vs : List V) (es : List (V × V)) (w u : V → R) (m : R)
    (mass : total vs w=1) (mean : total vs (fun i => w i*u i)=m)
    (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) (hw : ∀ i, 0 ≤ w i) (hm : 0 ≤ m)
    (mode : 94*signless es w u ≤ 15) (small : 50*defect es w u ≤ 1)
    (density : 20000*energy es w ≤ 3197) (center : 20*m ≤ 1) :
    ∃ f : V → R, (total vs f+total vs f=1) ∧ (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
      846000*energy es f ≤ 20291 := by
  obtain ⟨f,quota,box,pay⟩ := select vs es w u m mass mean hu hw hm
  refine ⟨f,quota,box,?_⟩
  have c := slack center
  have A := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 198810000000) (slack pay)
  have B := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 2115000000) (slack mode)
  have C := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 3976200000) (slack small)
  have D := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 39762000) (Ring.IsOrdered.mul_nonneg hm (slack density))
  have F := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 2350512300) c
  have G := Ring.IsOrdered.mul_nonneg (nat_nonneg (R:=R) 95367700) (Ring.IsOrdered.mul_nonneg c c)
  have all := addNonneg A (addNonneg B (addNonneg C (addNonneg D (addNonneg F G))))
  have scaled : 0 ≤ (1880000*(1+m)*(1+m))*(20291-846000*energy es f) := by
    calc
      (0:R) ≤ _ := all
      _ = _ := by grind
  have pos := Ring.IsOrdered.mul_pos (Ring.IsOrdered.mul_pos (nat_pos (R:=R) 1879999) (onePlus hm)) (onePlus hm)
  apply fromSlack
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  simpa [Semiring.mul_zero] using scaled

#print axioms bclnv_half
end SparseHalf.Regional
