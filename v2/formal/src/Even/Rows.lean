import Even.Binary

namespace L128.Bound23.Even
open Host

variable {a : Kernel} {f : Factor} {i m n : Nat}

theorem Kernel.rows_iff : a.rows f i n = true ↔
    ∀ x, i ≤ x → x < i+n → ∀ y < a.dim, a.entry f x y = true := by
  simp only [Kernel.rows,each_iff]
  constructor
  · intro h x hlo hhi y hy
    simpa only [Nat.add_sub_of_le hlo] using h (x-i) (by omega) y hy
  · intro h u hu y hy
    exact h (i+u) (by omega) (by omega) y hy

theorem Kernel.more (h₁ : a.rows f i m = true) (h₂ : a.rows f (i+m) n = true) :
    a.rows f i (m+n) = true := by
  rw [Kernel.rows_iff] at *
  intro x hlo hhi
  rcases Nat.lt_or_ge x (i+m) with h|h
  · exact h₁ _ hlo h
  · exact h₂ _ h (by omega)

theorem Kernel.joined (h : a.rows f 0 a.dim = true) (hn : 0 < a.dim) : a.Valid := by
  apply Kernel.success_sound (f:=f)
  rw [Kernel.success,h,Bool.and_true,decide_eq_true_eq]
  exact hn

end L128.Bound23.Even
#print axioms L128.Bound23.Even.Kernel.joined
