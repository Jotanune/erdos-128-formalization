import Curve.Frame

/- Marking a whole neighbourhood with probability q. A common supporting
quadratic proves the two-point convexity step even for zero residual
density or unit odds. -/
namespace L128.Curve.Reserve
open Erdos128 Universal
noncomputable section
set_option maxHeartbeats 1500000

def Frame.bill (p : Frame) (f y : ℝ) :=
  f*y*p.D + (y^2*(p.r - 2*p.D) - p.d^2*discount y p.s)/2
def Frame.low (p : Frame) := p.q-p.x*(1-p.q)
def Frame.high (p : Frame) := p.q*(1+p.x)

theorem Frame.high_mul (p : Frame) : p.high*p.d = p.q := by
  rw [high,mul_assoc,p.inv,mul_one]

theorem Frame.low_mul (p : Frame) : p.low*p.d = p.q-p.a := by
  unfold low
  linarith only [p.scale,congrArg (fun z => p.q*z) p.inv]

theorem Frame.low_mem (p : Frame) (h : p.a ≤ p.q) :
    0 ≤ p.low ∧ p.low ≤ 1 := by
  constructor
  · apply le_of_mul_le_mul_right _ p.dpos
    rw [zero_mul,p.low_mul]
    exact sub_nonneg.mpr h
  · apply le_of_mul_le_mul_right _ p.dpos
    linarith only [p.low_mul,p.sum,p.qle]

theorem Frame.high_mem (p : Frame) : 0 ≤ p.high ∧ p.high ≤ 1 := by
  constructor
  · apply le_of_mul_le_mul_right _ p.dpos
    rw [zero_mul,p.high_mul]
    exact p.qpos.le
  · apply le_of_mul_le_mul_right _ p.dpos
    linarith only [p.high_mul,p.sum,p.ahalf,p.qhalf]

theorem Frame.variance_id (p : Frame) :
    p.q*variance p.low + (1-p.q)*variance p.high = (1-p.x^2)*variance p.q := by
  unfold variance low high
  ring

theorem Frame.support (p : Frame) (h : p.a ≤ p.q) (z : ℝ) :
    (1-p.x^2)*(2*z*(variance p.q*p.s)-z^2*(4*variance p.q+p.r)) ≤
      p.q*discount p.low p.s + (1-p.q)*discount p.high p.s := by
  have h₀ := supporting (variance_nonneg (p.low_mem h).1 (p.low_mem h).2) p.snonneg z
  have h₁ := supporting (variance_nonneg p.high_mem.1 p.high_mem.2) p.snonneg z
  linarith only [mul_le_mul_of_nonneg_left h₀ p.qpos.le,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr p.qle),
    mul_le_mul_of_nonneg_left p.bound (sq_nonneg z),
    congrArg (fun y => (2*z*p.s-4*z^2)*y) p.variance_id]

theorem Frame.weighted (p : Frame) (h : p.a ≤ p.q) :
    (1-p.x^2)*(variance p.q)^2*(p.r-p.t)^2 ≤
      (p.d^2*(p.q*discount p.low p.s+(1-p.q)*discount p.high p.s))*(4*variance p.q+p.r) := by
  let v := variance p.q
  have hv : 0 ≤ v := variance_nonneg p.qpos.le p.qle
  have hr := p.rpos
  have he : 0 < 4*v+p.r := by positivity
  have hid : (2*(v*p.s/(4*v+p.r))*(v*p.s)-(v*p.s/(4*v+p.r))^2*(4*v+p.r))*
      (4*v+p.r) = (v*p.s)^2 := by
    field_simp
    ring
  calc
    _ = p.d^2*((1-p.x^2)*((v*p.s)^2)) := by rw [← p.residue]; ring
    _ = p.d^2*((1-p.x^2)*(2*(v*p.s/(4*v+p.r))*(v*p.s)-
        (v*p.s/(4*v+p.r))^2*(4*v+p.r))*(4*v+p.r)) := by rw [← hid];ring
    _ ≤ _ := by
      rw [mul_assoc (p.d^2) (p.q*discount p.low p.s+(1-p.q)*discount p.high p.s)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (p.support h _) he.le) (sq_nonneg p.d)

theorem Frame.gain (p : Frame) (h : p.a ≤ p.q) :
    discount p.q p.r ≤ variance p.q*p.x*p.t +
      p.d^2*(p.q*discount p.low p.s+(1-p.q)*discount p.high p.s) := by
  have hv := variance_nonneg p.qpos.le p.qle
  have hr := p.rpos
  have ht : p.x*(p.r-p.t) ≤ p.t := by
    linarith only [p.tlo,mul_nonneg p.xnonneg p.trunc]
  have hs : (p.x*(p.r-p.t))^2 ≤ p.t^2 :=
    pow_le_pow_left₀ (mul_nonneg p.xnonneg (sub_nonneg.mpr p.thi)) ht 2
  rw [discount,div_le_iff₀ (by positivity)]
  linarith only [p.weighted h,mul_le_mul_of_nonneg_left hs (sq_nonneg (variance p.q)),
    mul_le_mul_of_nonneg_left p.floor (mul_nonneg hv p.trunc)]

theorem Frame.first (p : Frame) (h : p.a ≤ p.q) :
    p.q*p.bill 1 p.low + (1-p.q)*p.bill 0 p.high ≤ p.q^2*(p.r/2)-discount p.q p.r/2 := by
  have ht := p.gain h
  rw [p.edge] at ht
  unfold bill
  unfold low high at ht ⊢
  unfold variance at ht
  linarith only [ht]

end
end L128.Curve.Reserve
#print axioms L128.Curve.Reserve.Frame.first
