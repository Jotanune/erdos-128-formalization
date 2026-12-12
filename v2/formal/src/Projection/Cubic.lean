import Projection.Affine

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Cover Lanes

structure Blend where
  x : ℤ
  y : ℤ
  z : ℤ

namespace Blend
def eval (p : Blend) (t : ℝ) :=
  (1-t)^2*p.x+2*t*(1-t)*p.y+t^2*p.z
def test (p : Blend) :=
  decide (0≤p.x ∧ 0≤p.z ∧ (0≤p.y ∨ p.y^2≤p.x*p.z))

theorem positive {p : Blend} (h : p.test=true) {t : ℝ} (ha : 0≤t) (hb : t≤1) :
    0 ≤ p.eval t := by
  obtain ⟨hl,hu,hy⟩:=of_decide_eq_true h
  have hx : (0:ℝ)≤p.x := by exact_mod_cast hl
  have hz : (0:ℝ)≤p.z := by exact_mod_cast hu
  have ht:=sub_nonneg.mpr hb
  unfold eval
  rcases hy with he|he
  · have hm : (0:ℝ)≤p.y := by exact_mod_cast he
    positivity
  have hp : (p.y:ℝ)^2≤p.x*p.z := by exact_mod_cast he
  rcases eq_or_lt_of_le hx with e|e
  · rw [←e,zero_mul] at hp
    have hh : (p.y:ℝ)=0 := by nlinarith
    rw [hh,←e, mul_zero,mul_zero,zero_add,zero_add]
    positivity
  apply nonneg_of_mul_nonneg_right _ e
  have i:=mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg t)
  linarith only [i,sq_nonneg ((1-t)*p.x+t*p.y)]
end Blend

/-- Bernstein coefficients with the binomial factors absorbed. -/
structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
namespace Cubic
def eval (p : Cubic) (t : ℝ) :=
  (1-t)^3*p.a+t*(1-t)^2*p.b+t^2*(1-t)*p.c+t^3*p.d
def zero : Cubic := ⟨0,0,0,0⟩
def add (p q : Cubic) : Cubic := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def scale (n : ℕ) (p : Cubic) : Cubic := ⟨n*p.a,n*p.b,n*p.c,n*p.d⟩
def bounds (p q : Cubic) := decide (p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c ∧ p.d≤q.d)
theorem eval_add (p q : Cubic) (t : ℝ) : (add p q).eval t=p.eval t+q.eval t := by
  simp only [add,eval,Int.cast_add];ring
theorem eval_scale (n : ℕ) (p : Cubic) (t : ℝ) : (scale n p).eval t=n*p.eval t := by
  simp only [scale,eval,Int.cast_mul,Int.cast_natCast];ring
theorem mono {p q : Cubic} (h : bounds p q=true) {t : ℝ}
    (ha : 0≤t) (hb : t≤1) : p.eval t ≤ q.eval t := by
  have ht:=sub_nonneg.mpr hb
  obtain ⟨h₁,h₂,h₃,h₄⟩:=of_decide_eq_true h
  have he {x y : ℤ} {s : ℝ} (h : x≤y) (hs : 0≤s) : s*x≤s*y :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs
  exact add_le_add (add_le_add (add_le_add (he h₁ (by positivity)) (he h₂ (by positivity)))
    (he h₃ (by positivity))) (he h₄ (by positivity))

def row (s : Slab) (x : Lanes.Term) (i : ℕ) : Cubic :=
  let a:=readCell x 0 i; let b:=readCell x 1 i
  if s.panel.nodes=2 then ⟨2*a,4*a+2*b,2*a+4*b,2*b⟩
  else let c:=readCell x 2 i; ⟨2*a,2*a+4*b,4*b+2*c,2*c⟩

theorem row_eval {s : Slab} (hn : s.panel.nodes=2 ∨ s.panel.nodes=3) (x : Lanes.Term)
    (i : ℕ) (t : ℝ) : (row s x i).eval t=2*nodeValue s x t i := by
  rcases hn with h|h
  · rw [two_nodes h]
    simp only [row,h,↓reduceIte,eval];push_cast;ring
  · rw [three_nodes h]
    simp only [row,h,show (3:ℕ)≠2 by decide,↓reduceIte,eval];push_cast;ring

def times (p : Blend) (u v : ℤ) : Cubic :=
  ⟨p.x*u,2*p.y*u+p.x*v,p.z*u+2*p.y*v,p.z*v⟩
theorem times_eval (p : Blend) (u v : ℤ) (t : ℝ) :
    (times p u v).eval t=p.eval t*((1-t)*u+t*v) := by
  simp only [times,eval,Blend.eval];push_cast;ring
end Cubic

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Blend.positive
#print axioms L128.Bound23.Price.Projection.Cubic.eval_add
#print axioms L128.Bound23.Price.Projection.Cubic.eval_scale
#print axioms L128.Bound23.Price.Projection.Cubic.mono
#print axioms L128.Bound23.Price.Projection.Cubic.row_eval
#print axioms L128.Bound23.Price.Projection.Cubic.times_eval
