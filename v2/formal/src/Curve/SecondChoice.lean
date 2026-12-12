import Curve.FirstChoice

/- Thinning the neighbourhood when it has too much mass to be kept as a
whole. The harmonic expression is monotone including both axes. -/
namespace L128.Curve.Reserve
open Erdos128 Universal
noncomputable section
set_option maxHeartbeats 1500000

def harmonic (A B : ℝ) := A*B/(A+B)
def tail (q z r : ℝ) := (1-z^2)*r+z^2*harmonic (4*q*z) r

variable {a b c d q r : ℝ}

theorem harmonic_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ harmonic a b := by
  unfold harmonic; positivity

theorem harmonic_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) (hd : b ≤ d) :
    harmonic a b ≤ harmonic c d := by
  have hc' := ha.trans hc
  have hd' := hb.trans hd
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have hh := harmonic_nonneg hc' hd'
    simpa [harmonic,← h] using hh
  have h' : 0 < c+d := h.trans_le (add_le_add hc hd)
  rw [harmonic,harmonic,div_le_div_iff₀ h h']
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg hb hd'),
    mul_le_mul_of_nonneg_left hd (mul_nonneg ha hc')]

theorem harmonic_scale (hd : 0 < d) (a b : ℝ) :
    harmonic (d*a) (d*b) = d*harmonic a b := by
  rw [harmonic,harmonic,← mul_add,mul_mul_mul_comm,mul_assoc,
    mul_div_mul_left _ _ hd.ne',mul_div_assoc]

theorem tail_id (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) :
    q^2*tail q (1-q) r = q^2*r-discount q r := by
  have hv := variance_nonneg hq hq'
  have he : 0 ≤ 4*q*(1-q)+r := by unfold variance at hv;linarith
  rcases he.eq_or_lt with h|h
  · have hz : r = 0 := by unfold variance at hv;linarith
    simp [hz,tail,discount,harmonic]
  unfold tail harmonic discount variance
  rw [← mul_assoc 4 q (1-q)]
  field_simp
  ring

theorem tail_scale (hd : 0 < d) (q z r : ℝ) :
    tail (d*q) z (d*r) = d*tail q z r := by
  unfold tail
  rw [show 4*(d*q)*z=d*(4*q*z) by ring,harmonic_scale hd]
  ring

theorem Frame.first_part (p : Frame) :
    (1-(1-p.high)^2)*(p.r-p.t) ≤ (1-(1-p.q)^2)*p.r := by
  have h₀ : 0 ≤ 1-(1-p.high)^2 := by
    nlinarith only [p.high_mem.1,p.high_mem.2]
  have h₂ : 0 ≤ 2-p.high := by linarith only [p.high_mem.2]
  have h₃ : p.q ≤ p.high := by
    unfold high
    linarith only [mul_nonneg p.qpos.le p.xnonneg]
  calc
    _ ≤ (1-(1-p.high)^2)*((1-p.x)*p.r) :=
      mul_le_mul_of_nonneg_left (by linarith only [p.tlo]) h₀
    _ = p.q*((1-p.x^2)*(2-p.high))*p.r := by unfold high;ring
    _ ≤ p.q*(2-p.q)*p.r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left h₂ (by linarith only [sq_nonneg p.x])).trans
          (by linarith only [h₃])) p.qpos.le) p.rpos.le
    _ = _ := by ring

theorem Frame.tail_bound (p : Frame) :
    tail p.q (1-p.high) (p.r-p.t) ≤ tail p.q (1-p.q) p.r := by
  have hz : 0 ≤ 1-p.high := sub_nonneg.mpr p.high_mem.2
  have hz' : 1-p.high ≤ 1-p.q := by
    unfold high
    linarith only [mul_nonneg p.qpos.le p.xnonneg]
  have hr := sub_nonneg.mpr p.thi
  have hk : 0 ≤ 4*p.q := mul_nonneg (by norm_num) p.qpos.le
  exact add_le_add p.first_part
    (mul_le_mul (pow_le_pow_left₀ hz hz' 2)
      (harmonic_mono (mul_nonneg hk hz) hr (mul_le_mul_of_nonneg_left hz' hk)
        (sub_le_self _ p.trunc)) (harmonic_nonneg (mul_nonneg hk hz) hr) (sq_nonneg _))

theorem Frame.bill_zero (p : Frame) (f : ℝ) : p.bill f 0 = 0 := by
  simp [bill,discount,variance]

theorem Frame.second (p : Frame) :
    p.a*p.bill (p.q/p.a) 0 + (1-p.a)*p.bill 0 p.high ≤
      p.q^2*(p.r/2)-discount p.q p.r/2 := by
  have ho : p.d*p.high=p.q := by rw [mul_comm,p.high_mul]
  have hs : tail p.q (1-p.high) (p.r-p.t) = p.d*tail p.high (1-p.high) p.s := by
    rw [← tail_scale p.dpos,ho,p.residue]
  rw [p.bill_zero, mul_zero,zero_add,show 1-p.a=p.d by linarith only [p.sum]]
  calc
    _ = p.q^2*tail p.q (1-p.high) (p.r-p.t)/2 := by
      rw [hs,bill,← p.outside,show p.q^2 = (p.d*p.high)^2 by rw [ho]]
      linarith only [congrArg (fun z => p.d^3*z)
        (tail_id p.high_mem.1 p.high_mem.2 p.snonneg)]
    _ ≤ p.q^2*tail p.q (1-p.q) p.r/2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left p.tail_bound (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [tail_id p.qpos.le p.qle p.rpos.le]; ring

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Frame.second
