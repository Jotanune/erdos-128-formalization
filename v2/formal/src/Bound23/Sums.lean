import Bound23.Rounding

namespace L128.Bound23.Lanes
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 512

def subtotal (n : ℕ) (xs : List Term) : ℕ := (xs.map (fun x => x.outputs n)).sum

def roundedTotal (n i : ℕ) (xs : List Term) : ℤ := (xs.map (fun x => x.ceiling n i)).sum

structure Verified (n count word : ℕ) (xs : List Term) : Prop where
  size : xs.length = count
  signed : xs.all (Term.test n) = true
  total : subtotal n xs = word

def inspect (n count word : ℕ) (xs : List Term) : Bool :=
  (xs.length == count) && xs.all (Term.test n) && (subtotal n xs == word)

variable {n count word k u : ℕ} {xs ys : List Term}

theorem certify (h : inspect n count word xs = true) : Verified n count word xs := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem Verified.append (hx : Verified n count word xs) (hy : Verified n k u ys) :
    Verified n (count+k) (word+u) (xs++ys) := by
  refine ⟨by rw [List.length_append,hx.size,hy.size],?_,?_⟩
  · rw [List.all_append,hx.signed,hy.signed]; rfl
  · rw [subtotal,List.map_append,List.sum_append]
    exact congrArg₂ Nat.add hx.total hy.total

theorem subtotal_step (hc : xs.length ≤ 16384) :
    ∀ i < n, digit (subtotal n xs) i ≤ xs.length * Qmax ∧
      (digit (subtotal n xs) i:ℤ) = roundedTotal n i xs + xs.length * (center:ℤ) := by
  induction xs with
  | nil =>
    intro i hi
    simp [digit,subtotal,roundedTotal]
  | cons a xs ih =>
    rw [List.length_cons] at hc
    have H := ih (by omega)
    have hmax : Qmax + 16384 * Qmax < base := by decide +kernel
    have h (j : ℕ) (hj : j < n) :
        digit (a.outputs n) j + digit (subtotal n xs) j < base := by
      exact lt_of_le_of_lt (Nat.add_le_add (a.output_bound n j hj).le
        ((H j hj).1.trans (Nat.mul_le_mul_right Qmax (by omega)))) hmax
    intro i hi
    have hs : subtotal n (a::xs) = a.outputs n + subtotal n xs := by
      rw [subtotal,List.map_cons,List.sum_cons];rfl
    rw [hs,digit_add hi h,List.length_cons]
    constructor
    · rw [Nat.add_mul,one_mul,Nat.add_comm (xs.length*Qmax)]
      exact Nat.add_le_add (a.output_bound n i hi).le (H i hi).1
    · rw [Nat.cast_add,(H i hi).2]
      simp only [roundedTotal,List.map_cons,List.sum_cons,Term.ceiling]
      push_cast
      ring

theorem Verified.cell (h : Verified n count word xs) (hc : count ≤ 16384) (i : ℕ) (hi : i < n) :
    roundedTotal n i xs = (digit word i:ℤ) - count * (center:ℤ) := by
  have H := (subtotal_step (xs:=xs) (h.size.le.trans hc) i hi).2
  rw [h.total,h.size] at H
  exact eq_sub_of_add_eq H.symm

theorem Verified.row (h : Verified n count word xs) {x : Term} (hx : x ∈ xs) {i : ℕ}
    (hi : i < n) :
    Ceiling.rounded decimal x.den (x.charged n i) (x.ceiling n i) = true :=
  Term.exact_ceiling (List.all_eq_true.mp h.signed _ hx) hi

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.Verified.cell
#print axioms L128.Bound23.Lanes.Verified.row
