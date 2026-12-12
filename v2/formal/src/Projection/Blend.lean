import Projection.Coupon

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


namespace Blend
def add (a b : Blend) : Blend := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def zero : Blend := ⟨0,0,0⟩
def const (x : ℤ) : Blend := ⟨x,x,x⟩
def scalar (r : ℤ) (a : Blend) : Blend := ⟨r*a.x,r*a.y,r*a.z⟩
def raise (q : ℕ) (u : ℤ) := -((-u)/(q:ℤ))
def weighted (r q : ℕ) (a : Blend) : Blend :=
  ⟨raise q (r*a.x),raise q (r*a.y),raise q (r*a.z)⟩

theorem add_eval (a b : Blend) (t : ℝ) :
    (add a b).eval t=a.eval t+b.eval t := by simp only [add,eval,Int.cast_add]; ring
theorem zero_eval (t : ℝ) : zero.eval t=0 := by simp [zero,eval]
theorem const_eval (a : ℤ) (t : ℝ) : (const a).eval t=a := by unfold const eval;dsimp;ring
theorem scalar_eval (a : ℤ) (p : Blend) (t : ℝ) : (scalar a p).eval t=a*p.eval t := by
  simp only [scalar,eval,Int.cast_mul];ring

theorem raised {q : ℕ} (u : ℤ) (h : 0<q) : u≤(q:ℤ)*raise q u := by
  have hn : (q:ℤ)≠0 := by exact_mod_cast h.ne'
  unfold raise
  linarith only [Int.ediv_mul_le (-u) hn]

theorem weighted_le (r : ℕ) {q : ℕ} (h : 0<q) (a : Blend) {t : ℝ}
    (ht : 0≤t) (ht' : t≤1) :
    (r/(q:ℝ))*a.eval t≤(weighted r q a).eval t := by
  have hm (x : ℤ) : (r:ℝ)*x≤q*(raise q (r*x):ℝ) := by
    exact_mod_cast raised (r*x) h
  have hu:=sub_nonneg.mpr ht'
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by exact_mod_cast h : (0:ℝ)<q)).mpr
  simp only [weighted,eval]
  linarith only [mul_le_mul_of_nonneg_left (hm a.x) (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left (hm a.y) (show 0≤2*t*(1-t) by positivity),
    mul_le_mul_of_nonneg_left (hm a.z) (sq_nonneg t)]
end Blend

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Blend.add_eval
#print axioms L128.Bound23.Price.Projection.Blend.zero_eval
#print axioms L128.Bound23.Price.Projection.Blend.const_eval
#print axioms L128.Bound23.Price.Projection.Blend.scalar_eval
#print axioms L128.Bound23.Price.Projection.Blend.raised
#print axioms L128.Bound23.Price.Projection.Blend.weighted_le
