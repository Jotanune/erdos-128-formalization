import Fork.Blend

/- Products in the conditional pair law. A common positive multiplier
is used for every summand of one inequality. The certificate checks all
denominator clearings by multiplication back into the integers. -/
namespace L128.Bound23.Price.Fork
set_option maxHeartbeats 1500000

structure Monomial where
  a : ℤ
  b : ℕ
  x : Blend
  y : Blend

namespace Monomial

def den (z : Monomial) := max z.b 1*z.x.den*z.y.den
def coeff (w : ℕ) (z : Monomial) : ℤ := (w:ℤ)*z.a/(z.den:ℤ)
def good (w : ℕ) (z : Monomial) := z.coeff w*z.den == (w:ℤ)*z.a
def outer (w : ℕ) (z : Monomial) : Outer := ⟨z.coeff w,z.x.col,z.y.col⟩

noncomputable section

def evalAt (n : ℕ) (f : Vec) (z : Monomial) :=
  (z.a:ℝ)/(max z.b 1:ℕ)*Blend.value n f z.x*Blend.value n f z.y
def amount (n : ℕ) (f : Vec) (xs : List Monomial) := (xs.map (evalAt n f)).sum

theorem evaluate {z : Monomial} {w : ℕ} (h : z.good w=true) (n : ℕ) (f : Vec) :
    (z.outer w).evalAt n f=w*z.evalAt n f := by
  rw [good,beq_iff_eq] at h
  have ha : (z.coeff w:ℝ)*((max z.b 1:ℕ)*z.x.den*z.y.den:ℝ)=(w:ℝ)*z.a := by
    unfold den at h
    exact_mod_cast h
  have hu := z.x.pos'.ne'
  have hv := z.y.pos'.ne'
  have hb : (0:ℝ) < (max z.b 1:ℕ) := by exact_mod_cast (show 0<max z.b 1 by omega)
  simp only [outer,Outer.evalAt,evalAt,Blend.value]
  field_simp
  push_cast at ha
  linarith only [congrArg (fun t : ℝ => t*eval n f z.x.col*eval n f z.y.col) ha]

theorem paid {xs : List Monomial} {w n : ℕ} {f : Vec}
    (h : xs.all (good w)=true) (ha : 0 ≤ amount n f xs) :
    0 ≤ price n f (xs.map (outer w)) := by
  apply le_trans (mul_nonneg (Nat.cast_nonneg w) ha)
  apply le_of_eq
  rw [price,amount,List.map_map]
  have hu : ∀ i ∈ xs, (outer w i).evalAt n f=w*evalAt n f i :=
    fun i hi => evaluate (List.all_eq_true.mp h i hi) n f
  clear ha h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    change _ = (outer w x).evalAt n f + _
    rw [hu x List.mem_cons_self,ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))]

end
end Monomial
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Monomial.paid
