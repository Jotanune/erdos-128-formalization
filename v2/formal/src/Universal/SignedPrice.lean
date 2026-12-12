import Universal.Light
import Verify.Bernstein

/-! S130–S159 §4. Five polynomial tests from the two signs and the three
closed subintervals of the light case. The tests are on the full intervals.
The constant k is constrained separately for its matrix majorant. -/
namespace L128.Universal.Price
open Erdos128
noncomputable section
set_option maxHeartbeats 800000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P H : V → ℝ}
variable {b y d s A K k c : ℝ}

def signed (A K k c d p : ℝ) := p-K*d+A*d^2+k*|d|-c

def shortPoly (b m D A e y : ℝ) :=
  m+(D-m)*y+(A-D+4*b)*y^2+(-A-e)*y^3+e*y^4

def posPoly (b m D A y : ℝ) := m+b/12+(D+b/6)*y+(A+2*b+b/12)*y^2

def midPoly (b m D A e y : ℝ) :=
  m+(D+b/12)*y+(A+4*b+b/6)*y^2+(2*b+b/12-e)*y^3

def endPoly (b m D A y : ℝ) := m+(D+b/12)*y+(A+2*b+b/12)*y^2

structure Supports (b s A K k c : ℝ) : Prop where
  nonnegative : 0 ≤ k
  shortPlus : ∀ y, 0 ≤ y → y ≤ 1/5 → 0 ≤ shortPoly b (2*b-c) (4*b+k-K) A 0 y
  shortMinus : ∀ y, 0 ≤ y → y ≤ 1/5 → 0 ≤ shortPoly b (2*b-c) (4*b+k+K-s) A (3/16) y
  positive : ∀ y, 1/5 ≤ y → y ≤ 1 → 0 ≤ posPoly b (2*b-c) (4*b+k-K) A y
  middle : ∀ y, 1/5 ≤ y → y ≤ 33/100 → 0 ≤ midPoly b (2*b-c) (4*b+k+K-s) A (3/16) y
  last : ∀ y, 33/100 ≤ y → y ≤ 1 → 0 ≤ endPoly b (2*b-c) (4*b+k+K-s) A y

theorem deletion_short (tf : TriangleFree G) (ce : NoCheapHalf G w b)
    (hb : 23/1000 ≤ b) (hH : Subweight w H) (hm : ∑ v, H v = (1+y)/2)
    (hy : 0 ≤ y) (hu : y ≤ 1/5) :
    2*b*(1+y) ≤ (1-y)*(2*energy G H) := by
  have ht := deletion tf ce hb hH hm hy
  rw [loss,min_eq_left (show y^2 ≤ 1/25 by nlinarith)] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 1+y by linarith)
  linarith only [ht]

theorem deletion_long (tf : TriangleFree G) (ce : NoCheapHalf G w b)
    (hb : 23/1000 ≤ b) (hH : Subweight w H) (hm : ∑ v, H v = (1+y)/2)
    (hy : 1/5 ≤ y) :
    25/12*b*(1+y)^2 ≤ 2*energy G H := by
  have ht := deletion tf ce hb hH hm (by linarith)
  rw [loss,min_eq_right (show 1/25 ≤ y^2 by nlinarith)] at ht
  linarith only [ht]

theorem heavy_price (tf : TriangleFree G) (ce : NoCheapHalf G w b)
    (hb : 23/1000 ≤ b) (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hs : Supports b s A K k c) :
    0 ≤ signed A K k c d (2*energy G P) := by
  rw [signed,abs_of_nonneg hd]
  rcases le_total d (1/5) with h|h
  · have hh := hs.shortPlus d hd h
    unfold shortPoly at hh
    apply nonneg_of_mul_nonneg_right _ (show 0 < 1-d by linarith)
    linarith only [hh,deletion_short tf ce hb hp hm hd h]
  · have hh := hs.positive d h hu
    unfold posPoly at hh
    linarith only [hh,deletion_long tf ce hb hp hm h]

theorem Split.light_price (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hy : 0 ≤ y) (hu : y ≤ 1) (hs : Supports b s A K k c) :
    (s-density G w)*y ≤ signed A K k c (-y) (2*energy G P) := by
  rw [signed,abs_neg,abs_of_nonneg hy]
  rcases le_total y (1/5) with hl|hl
  · have hh := hs.shortMinus y hy hl
    unfold shortPoly at hh
    have hc := mul_le_mul_of_nonneg_left (deletion_short tf ce hb h.rest h.other hy hl) hy
    have hp : 0 < 1-y := by linarith
    have ht := mul_le_mul_of_nonneg_left (h.light_fill tf ce hy) hp.le
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,hh,hc]
  have hc := deletion_long tf ce hb h.rest h.other hl
  rcases le_total y (33/100) with hr|hr
  · have hh := hs.middle y hl hr
    unfold midPoly at hh
    linarith only [hh,h.light_fill tf ce hy,mul_le_mul_of_nonneg_left hc hy]
  · have hh := hs.last y hr hu
    unfold endPoly at hh
    have hp : 0 < 1+y := by linarith
    have he : y/(1+y)*(25/12*b*(1+y)^2) = 25/12*b*y*(1+y) := by field_simp; ring
    linarith only [hh,h.light_proportional ce hy,he,
      mul_le_mul_of_nonneg_left hc (div_nonneg hy hp.le)]

theorem signed_price (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b) (hp : Subweight w P)
    (hm : ∑ v, P v = (1+d)/2) (hs : Supports b s A K k c) :
    (s-density G w)*max (-d) 0 ≤ signed A K k c d (2*energy G P) := by
  rcases le_total 0 d with hd|hd
  · have hu : d ≤ 1 := by
      have hh := Finset.sum_le_sum (s:=Finset.univ) fun v _ => (hp v).2
      linarith only [hh,hw.2,hm]
    rw [max_eq_right (neg_nonpos.mpr hd),mul_zero]
    exact heavy_price tf ce hb hp hm hd hu hs
  · have hu : -d ≤ 1 := by
      have hh := Finset.sum_nonneg (s:=Finset.univ) fun v _ => (hp v).1
      linarith only [hh,hm]
    have h := complement hw hp (y:=-d) (by linarith only [hm])
    rw [max_eq_left (neg_nonneg.mpr hd)]
    simpa only [neg_neg] using h.light_price tf ce hb (neg_nonneg.mpr hd) hu hs

end
end L128.Universal.Price
#print axioms L128.Universal.Price.signed_price
