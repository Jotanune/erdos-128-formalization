import Tariff.Spec

namespace L128.Tariff
open Erdos128 Finset Colours
open scoped Classical
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u


structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

namespace Poly

def val (p : Poly) (t : ℝ) : ℝ :=
  p.a*(1-t)^5+5*p.b*t*(1-t)^4+10*p.c*t^2*(1-t)^3+
  10*p.d*t^3*(1-t)^2+5*p.e*t^4*(1-t)+p.f*t^5

def left (p : Poly) : Poly :=
  ⟨32*p.a, 16*(p.a+p.b), 8*(p.a+2*p.b+p.c),
   4*(p.a+3*p.b+3*p.c+p.d), 2*(p.a+4*p.b+6*p.c+4*p.d+p.e),
   p.a+5*p.b+10*p.c+10*p.d+5*p.e+p.f⟩

def right (p : Poly) : Poly :=
  ⟨p.a+5*p.b+10*p.c+10*p.d+5*p.e+p.f,
   2*(p.b+4*p.c+6*p.d+4*p.e+p.f), 4*(p.c+3*p.d+3*p.e+p.f),
   8*(p.d+2*p.e+p.f),16*(p.e+p.f),32*p.f⟩

theorem val_left (p : Poly) (t : ℝ) : p.left.val t=32*p.val (t/2) := by
  simp only [val,left];push_cast;ring

theorem val_right (p : Poly) (t : ℝ) : p.right.val t=32*p.val ((t+1)/2) := by
  simp only [val,right];push_cast;ring

def good (p : Poly) : Bool :=
  decide (0≤p.a) && decide (0≤p.b) && decide (0≤p.c) && decide (0≤p.d) &&
    decide (0≤p.e) && decide (0≤p.f)

theorem good_val {p : Poly} (h : p.good=true) (t : ℝ) (hl : 0≤t) (hr : t≤1) :
    0 ≤ p.val t := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩:=h
  have ht:=sub_nonneg.mpr hr
  unfold val
  positivity

end Poly

end
end L128.Tariff
#check L128.Tariff.Poly.val_left
#print axioms L128.Tariff.Poly.val_left
#check L128.Tariff.Poly.val_right
#print axioms L128.Tariff.Poly.val_right
#check L128.Tariff.Poly.good_val
#print axioms L128.Tariff.Poly.good_val
