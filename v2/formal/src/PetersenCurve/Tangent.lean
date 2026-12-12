import PetersenCurve.Trace

namespace L128.PetersenCurve
open Erdos128 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {x y T h a n s q j J C K : ℝ}

theorem Offers.cancel (z : Offers T a h s n j J q C K)
    (hy : y=1/2+h) (hp : 0<h)
    (hs : s=1/2-a) (hu : 0<s) (hn : n=s+h) :
    2*T*(a*s+n^2) ≤ s*j ∧
    2*T*(a*s+n^2) ≤ s*(y*(q+j)+h*C) := by
  have hh : 0 < n := by linarith
  have e : 2*T*(a*s+n^2) ≤ s*j := by
    have H := mul_le_mul_of_nonneg_left z.takeA hu.le
    have L := z.takeZ
    rw [hn,hs] at L ⊢
    rw [hs] at H
    linarith only [L,H]
  refine ⟨e,?_⟩
  have u : T*(a*s+n^2) ≤ s*(y*q+h*C+h*j) := by
    have A := mul_le_mul_of_nonneg_left z.addA (mul_nonneg hh.le hu.le)
    have B := mul_le_mul_of_nonneg_left z.addZ hu.le
    have D := mul_le_mul_of_nonneg_left z.takeZ hp.le
    apply (mul_le_mul_left hh).mp
    rw [show y=a+n by linarith only [hy,hs,hn]]
    rw [hn] at A B D ⊢
    linarith only [A,B,D]
  rw [hy] at u ⊢
  linarith only [e,u]

def line (x y h a T : ℝ) := T*x*y+8*T*h^2*(a-y/2)

theorem touch (hT : 0 ≤ T) (hh : h=1/2-x) (hy : y=1-x)
    (hs : s=1/2-a) (hu : 0<s) (hn : n=s+h)
    {b : ℝ} (hb : 2*T*(a*s+n^2) ≤ s*b) : line x y h a T ≤ x^2*b := by
  have E : s*line x y h a T + 8*T*h^2*(a-y/2)^2 = x^2*(2*T*(a*s+n^2)) := by
    unfold line
    rw [hn,hs,hh,hy]
    ring
  have P : 0 ≤ 8*T*h^2*(a-y/2)^2 := by positivity
  apply (mul_le_mul_left hu).mp
  linarith only [E,P,mul_le_mul_of_nonneg_left hb (sq_nonneg x)]

theorem short_trace (hT : 0 ≤ T) (hh : h=1/2-x) (hy : y=1-x)
    (hu : 0<y) (hp : 0≤h) (ha : a ≤ h)
    (he : 4*y^2*T ≤ j) (hf : y^2*T ≤ y^2*q+y*h*C+h^2*j) :
    line x y h a T ≤ x^2*j ∧ line x y h a T ≤ x^2*(y*(q+j)+h*C) := by
  have hother : 4*y^2*T ≤ y*(q+j)+h*C := by
    have plus := mul_le_mul_of_nonneg_left he
      (show 0 ≤ y^2-h^2 by
        have h₀ : y-h = 1/2 := by linarith
        have h₁ : 0 ≤ y+h := by linarith
        linarith only [mul_nonneg (show 0 ≤ y-h by linarith) h₁])
    apply (mul_le_mul_left hu).mp
    rw [hy,hh] at plus hf ⊢
    linarith only [plus,hf]
  have lt : line x y h a T ≤ x^2*(4*y^2*T) := by
    have z : 0 ≤ 4*T*h^2*(x^2+2*(h-a)) := by
      have hh₀ : 0 ≤ h-a := sub_nonneg.mpr ha
      positivity
    unfold line
    rw [hh] at z ⊢
    rw [hy]
    linarith only [z]
  exact ⟨lt.trans (mul_le_mul_of_nonneg_left he (sq_nonneg x)),
    lt.trans (mul_le_mul_of_nonneg_left hother (sq_nonneg x))⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}

/-- The two prices have the same tangent for every independent trace,
    including an empty trace or a partial selection on the large shore.
    Both inequalities are multiplied by x^2. -/
theorem tangent (hw : Normalized w) (hNo : NoCheapHalf G w T) (hT : 0<T)
    (d : Sides w X Y x y) (hx : 0<x) (hu : x<1/2)
    (p : Split G Y A Z a (y-a)) :
    line x y (1/2-x) a T ≤ x^2*energy G Y ∧
    line x y (1/2-x) a T ≤ x^2*(y*(energy G X + energy G Y)+(1/2-x)*interaction G X Y) := by
  have hy := d.xy hw
  have hp : 0 < 1/2-x := sub_pos.mpr hu
  have hv : 1/2≤y := by linarith
  rcases le_total a (1/2-x) with ha|ha
  · exact short_trace hT.le rfl hy (by linarith) hp.le ha (d.scaled hNo hv)
      (d.buy hNo hv hx.le rfl hp.le)
  have hs : 0 < 1/2-a := sub_pos.mpr (trace_lt d hNo hT p)
  have hn : y-a=1/2-a+(1/2-x) := by linarith
  have e := (offers d hNo p rfl hp rfl hs hn ha).cancel (y:=y) (by linarith) hp rfl hs hn
  exact ⟨touch hT.le rfl hy rfl hs hn e.1,touch hT.le rfl hy rfl hs hn e.2⟩

end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.tangent

