import OMA.Weighted
import Universal.Light
import Verify.Bernstein

/-! S160R. Keep the density hypothesis explicit. The coefficient 3/50
uses the proved S60 law. The coefficient 9/125 needs the M6 law. -/
namespace L128.Universal.Price
open Erdos128 Fill Bernstein
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P H : V → ℝ}
variable {b y d C k : ℝ}

/-- The IN23 heavy-side coefficient has strict slack at every d>0. -/
theorem enhanced (hb : 23/1000 ≤ b) (hu : b < 1/16) :
    OMA.Potential.Range b (1601/10000) := by
  refine ⟨by linarith,hu,by norm_num,by norm_num,by linarith,?_⟩
  intro t ht
  linarith only [hb,ht,mul_le_mul_of_nonneg_right hb ht,sq_nonneg (t-189/500)]

theorem strict_heavy (tf : TriangleFree G) (ce : NoCheapHalf G w b)
    (hb : 23/1000 ≤ b) (hu : b < 1/16) (hp : Subweight w P)
    (hm : ∑ v, P v = (1+d)/2) (hd : 0 < d) (hd' : d ≤ 1) :
    2*b + 4*b*d + 2/25*d^2 < 2*energy G P := by
  have h := (enhanced hb hu).profile.lower tf ce hp (t:=d/2)
    (by linarith only [hm]) (by linarith) (by linarith)
  unfold OMA.Potential.F at h
  linarith only [h,sq_pos_of_pos hd]

theorem light_tail {r : ℝ} (hr : 691/2500 ≤ r) (hl : 3/10 ≤ y) (hu : y ≤ 1)
    (hk : k ≤ 9/125) :
    2*(29/1250) + (4*(29/1250)-r)*y + k*y^2 ≤ 0 := by
  have hy : 0 ≤ y := by linarith
  linarith only [mul_le_mul_of_nonneg_right hr hy,mul_le_mul_of_nonneg_right hk (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl]

theorem Split.light_curve (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (29/1250)) (hr : 691/2500 ≤ density G w)
    (hy : 0 ≤ y) (hu : y ≤ 1) (hk : k ≤ 9/125)
    (hs : ∀ u : ℝ, 0 ≤ u → u ≤ 3/10 → k ≤ 4*(29/1250)+(2/25-C)*u)
    (model : y ≤ 3/10 → Model G H (y/2) (y/(1+y)) (C*y^3/(2*(1+y)))) :
    2*(29/1250)+(4*(29/1250)-density G w)*y+k*y^2 ≤ 2*energy G P := by
  rcases le_total y (3/10) with hl | hl
  · have hh := OMA.Potential.heavy tf ce (by norm_num) (by norm_num) h.rest h.other hy hu
    have hc := h.light_cubic ce hy (model hl)
    linarith only [hc,mul_le_mul_of_nonneg_left hh hy,
      mul_le_mul_of_nonneg_right (hs y hy hl) (sq_nonneg y)]
  · exact (light_tail hr hl hu hk).trans
      (mul_nonneg (by norm_num) (energy_nonneg _ (fun v => (h.bought v).1)))

theorem Split.s160_short (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (29/1250)) (hr : 691/2500 ≤ density G w)
    (hy : 0 ≤ y) (hu : y ≤ 1) :
    2*(29/1250)+(4*(29/1250)-density G w)*y+3/50*y^2 ≤ 2*energy G P :=
  h.light_curve tf ce hr hy hu (by norm_num) (C:=3/16)
    (by intro u _ hl; linarith only [hl]) (fun _ => h.s60 tf hy)

/-- This assumption is local to the complement and to y ≤ 3/10. -/
theorem Split.s160_of_m6 (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w (29/1250)) (hr : 691/2500 ≤ density G w)
    (hy : 0 ≤ y) (hu : y ≤ 1)
    (m6 : y ≤ 3/10 → Model G H (y/2) (y/(1+y)) ((4/27)*y^3/(2*(1+y)))) :
    2*(29/1250)+(4*(29/1250)-density G w)*y+9/125*y^2 ≤ 2*energy G P :=
  h.light_curve tf ce hr hy hu le_rfl (C:=4/27)
    (by intro u _ hl; linarith only [hl]) m6

theorem S160 (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (29/1250)) (hr : 691/2500 ≤ density G w)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2) :
    (0 ≤ d → 2*(29/1250)+4*(29/1250)*d+2/25*d^2 ≤ 2*energy G P) ∧
    (d ≤ 0 → 2*(29/1250)+(density G w-4*(29/1250))*d+3/50*d^2 ≤ 2*energy G P) := by
  constructor
  · intro hd
    apply OMA.Potential.heavy tf ce (by norm_num) (by norm_num) hp hm hd
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun v _ => (hp v).2
    linarith only [hh,hw.2,hm]
  · intro hd
    have hh := Finset.sum_nonneg (s:=Finset.univ) fun v _ => (hp v).1
    have h := complement hw hp (y:=-d) (by linarith only [hm])
    linarith only [h.s160_short tf ce hr (neg_nonneg.mpr hd) (by linarith only [hh,hm])]

end
end L128.Universal.Price
#print axioms L128.Universal.Price.strict_heavy
#print axioms L128.Universal.Price.Split.s160_of_m6
#print axioms L128.Universal.Price.S160
