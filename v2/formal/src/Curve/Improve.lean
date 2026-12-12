import Universal.S160

/- A deletion certificate for one improved quadratic piece. The root
is obtained by an actual degree-moment argument. Full deletion and
partial deletion are both performed on the given physical subweight. -/
namespace L128.Curve
open Erdos128 Universal OMA.Potential
noncomputable section
set_option maxHeartbeats 1300000
def level {K : Type*} [Field K] (c u : K) := 2*(23/1000) + 4*(23/1000)*u + c*u^2
def mass {K : Type*} [Field K] (u : K) := (1+u)/2
def whole {K : Type*} [Field K] (c σ j u v : K) :=
  mass u * ((u-v)^2/2 - σ*(u-v) + level j v - level c u) + 2*σ*level c u
def part {K : Type*} [Field K] (c σ u : K) :=
  4*σ*level c u - mass u*(σ+4*(23/1000)+c*u)^2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H w : V → ℝ}
variable {c u j σ d S E : ℝ}

theorem small_start (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (hH : Subweight w H) (hm : ∑ v,H v = mass u)
    (hu : 0 ≤ u) (hh : u ≤ 1/5) (hj : j*(1-u) ≤ 4*(23/1000)) :
    level j u ≤ 2*energy G H := by
  have h := deletion tf ce le_rfl hH hm hu
  rw [loss,min_eq_left (by nlinarith only [hu,hh])] at h
  have hl : 0 < 1-u^2 := by nlinarith only [hu,hh]
  apply le_of_mul_le_mul_right _ hl
  unfold level
  linarith only [h,mul_nonneg (show 0 ≤ u^2*(1+u) by positivity) (sub_nonneg.mpr hj)]

theorem base_start (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (hH : Subweight w H) (hm : ∑ v,H v = mass u)
    (hu : 0 ≤ u) (hh : u ≤ 1) : level (2/25) u ≤ 2*energy G H :=
  heavy tf ce le_rfl (by norm_num) hH hm hu hh

theorem whole_contradiction (hσ : σ < mass u / 2)
    (he : 2*E < level c u) (hr : 2*σ*E ≤ mass u*(S-d^2+σ*d))
    (hm : 0 < mass u) (hj : level j (u-2*d) ≤ 2*(E-S))
    (hf : 0 ≤ whole c σ j u (u-2*d)) : False := by
  unfold whole at hf
  linarith only [mul_le_mul_of_nonneg_left hj hm.le,hr,hf,
    mul_pos (sub_pos.mpr hσ) (sub_pos.mpr he)]

theorem partial_contradiction (hσ : σ < mass u / 2)
    (he : 2*E < level c u) (hr : 2*σ*E ≤ mass u*(S-d^2+σ*d))
    (hm : 0 < mass u) (hu : 0 < u) (hd : u/2 ≤ d)
    (hh : 23/1000 ≤ E-(u/2)/d*S) (hp : 0 ≤ part c σ u) : False := by
  have hd' : 0 < d := by linarith only [hd,hu]
  have hpart : u*S ≤ d*(2*E-2*(23/1000)) := by
    have e : (u/2)/d*S*d = (u/2)*S := by field_simp; ring
    linarith only [mul_le_mul_of_nonneg_right hh hd'.le,e]
  have hs : mass u * (4*(23/1000)+c*u)*d + σ*(2*E-level c u) ≤ mass u*S := by
    unfold part at hp
    linarith only [hp,hr,mul_nonneg hm.le (sq_nonneg (2*d-(σ+4*(23/1000)+c*u)))]
  have hq : 0 < mass u*d-u*σ := by
    linarith only [mul_lt_mul_of_pos_left hσ hu,mul_le_mul_of_nonneg_left hd hm.le]
  have hc := mul_pos hq (sub_pos.mpr he)
  unfold level at hc hs
  linarith only [hc,mul_le_mul_of_nonneg_left hs hu.le,mul_le_mul_of_nonneg_left hpart hm.le]

theorem improve (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (hH : Subweight w H) (hm : ∑ v,H v = mass u)
    (hu : 0 < u) (hs : 0 < σ) (hs' : σ < mass u / 2)
    (hp : 0 ≤ part c σ u)
    (hf : ∀ {K : V → ℝ} {v}, Subweight w K → (∑ i,K i) = mass v → 0 ≤ v → v ≤ u →
      ∃ j, level j v ≤ 2*energy G K ∧ 0 ≤ whole c σ j u v) :
    level c u ≤ 2*energy G H := by
  have hM : 0 < mass u := by unfold mass; positivity
  have hE : 0 < energy G H := lt_of_lt_of_le (by positivity)
    (proportional ce hH hm (by unfold mass; linarith))
  have hn := fun i => (hH i).1
  obtain ⟨v,hv,hr⟩ := root G hn hm hM hs hE
  have ht : ∑ i,H i = 1/2+u/2 := by rw [hm,mass]; ring
  by_contra! h
  rcases le_total (weightedDegree G H v) (u/2) with hd|hd
  · obtain ⟨hK,hk,he⟩ := remove_all tf hn ht v
    have hh := fun i => And.intro (hK i).1 ((hK i).2.trans (hH i).2)
    obtain ⟨j,hj,hf⟩ := hf hh (v:=u-2*weightedDegree G H v)
      (by rw [hk,mass]; ring) (by linarith only [hd]) (by linarith only [hv])
    rw [he] at hj
    exact whole_contradiction hs' h hr hM hj hf
  · obtain ⟨z,hz,he⟩ := remove_part tf hn ht (by linarith only [hu]) v hd
    have hh := ce z (extend hz hH)
    rw [he] at hh
    exact partial_contradiction hs' h hr hM hu hd hh hp

end
end L128.Curve
#print axioms L128.Curve.small_start
#print axioms L128.Curve.base_start
#print axioms L128.Curve.improve

