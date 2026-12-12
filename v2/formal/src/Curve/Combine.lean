import Curve.Laws
import Curve.SecondChoice

/- Conditional selection on the residual weight and mixing at the
chosen neighbourhood. The support induction is in Curve.Gain. -/
namespace L128.Curve.Reserve
open Erdos128 Universal Universal.Fill
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B U : V → ℝ} {p : Frame}

structure Geometry (G : SimpleGraph V) (U A B : V → ℝ) (p : Frame) : Prop where
  split : ∀ i,A i+B i=U i
  nonneg : ∀ i,0 ≤ A i
  mass : ∑ i,A i=p.a
  independent : energy G A=0
  between : interaction G A B=p.D
  outside : 2*energy G B=p.r-2*p.D
  density_eq : density G U=p.r

theorem Geometry.add (h : Geometry G U A B p) {f y : ℝ} (hf : 0 ≤ f)
    (hf' : f ≤ 1) (hm : f*p.a+y*p.d=p.q) (law : Basic G (unit B p.d) y) :
    Lottery G U p.q (fun i => f*A i+y*B i) (p.bill f y) := by
  have he : density G (unit B p.d)=p.s := by
    apply mul_left_cancel₀ (sq_pos_of_pos p.dpos).ne'
    unfold density
    linarith only [unit_energy G B p.dpos,h.outside,p.outside]
  have hl := add_fraction (law.scale p.dpos (recover B p.dpos)) h.nonneg h.split hf hf'
    (M:=p.q) (by rw [h.mass,hm])
  rw [h.independent,h.between,he] at hl
  have hb : f^2*0+f*y*p.D+(y^2*energy G B-p.d^2*discount y p.s/2)=p.bill f y := by
    unfold Frame.bill
    rw [← h.outside]
    ring
  exact hb ▸ hl

theorem Geometry.conclude (h : Geometry G U A B p)
    (ih : ∀ y,0 ≤ y → y ≤ 1 → Basic G (unit B p.d) y) : Basic G U p.q := by
  have hi := h.add (f:=0) le_rfl zero_le_one (by rw [zero_mul,zero_add,p.high_mul])
      (ih p.high p.high_mem.1 p.high_mem.2)
  have he : energy G U=p.r/2 := by
    have hu := h.density_eq
    unfold density at hu
    linarith only [hu]
  unfold Basic
  rw [he,h.density_eq]
  rcases le_total p.a p.q with hx|hx
  · have hl := h.add (f:=1) zero_le_one le_rfl (by rw [one_mul,p.low_mul];ring)
      (ih p.low (p.low_mem hx).1 (p.low_mem hx).2)
    apply hl.mix hi p.qpos.le p.qle _ (p.first hx)
    intro i
    rw [← h.split]
    unfold Frame.high Frame.low
    ring
  · have hl := h.add (f:=p.q/p.a) (div_nonneg p.qpos.le p.apos.le)
      ((div_le_one p.apos).mpr hx) (by rw [div_mul_cancel₀ _ p.apos.ne',zero_mul,add_zero])
      (ih 0 le_rfl zero_le_one)
    apply hl.mix hi p.apos.le (by linarith only [p.ahalf]) _ p.second
    intro i
    rw [← h.split,show 1-p.a=p.d by linarith only [p.sum]]
    simp only [zero_mul,add_zero,zero_add]
    rw [← mul_assoc, mul_div_cancel₀ _ p.apos.ne',← mul_assoc,mul_comm p.d,p.high_mul,mul_add]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Geometry.conclude
