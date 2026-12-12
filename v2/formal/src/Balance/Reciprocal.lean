import Selection.Bernstein
import Selection.Cut

/- Scalar calculation for a balanced two-way cut. The affine majorant
   g has weighted mean one. Its contact point with the regular example
   is d = r = 1/3. No strict gap near that example is needed. -/
namespace L128.Balance
open L128.Selection
noncomputable section
set_option maxHeartbeats 1300000

def guard (r d : ℝ) := 1 + (15/2)*(d-r)
def poly (r d : ℝ) := (4*r-1)*(1-2*d)+(8*r-1)*d^2
def width (d : ℝ) := 1-2*d+2*d^2
def disc (d : ℝ) := -49+742*d-2249*d^2+2960*d^3-1600*d^4

theorem positive_disc {d : ℝ} (hd : 1/10 ≤ d) (hu : d ≤ 1/2) : 0 < disc d := by
  let t := (10*d-1)/4
  have ht : 0 ≤ t := by unfold t; linarith
  have hv : t ≤ 1 := by unfold t; linarith
  rw [show disc d = bern4 t (551/100) (4297/100) (12473/300) (769/20) (119/4) by
    unfold disc bern4 t
    ring]
  exact bern4_pos ht hv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem quartic (r d : ℝ) :
    480*width d*(8*d^3-guard r d*poly r d) =
      (30*width d*(4*r-1)+15*d^2-(60*d-7)*width d)^2+(3*d-1)^2*disc d := by
  unfold width guard poly disc
  ring

theorem reciprocal {r d T : ℝ} (hr : 1/4 ≤ r) (hd : d ≤ 1/2)
    (ht : 0 < T) (hg : 0 ≤ guard r d) (h : d^2 ≤ T*guard r d) :
    poly r d ≤ 8*d*T := by
  have hl : 1/10 ≤ d := by unfold guard at hg;linarith
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hl
  have hpos : 0 < guard r d := pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le h) ht.le
  have hc : 0 < width d := by
    unfold width
    linarith only [sq_nonneg (d-1/2)]
  have he : 0 ≤ 8*d^3-guard r d*poly r d := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 480*width d by positivity)
    rw [quartic]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (positive_disc hl hd).le)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he,mul_le_mul_of_nonneg_left h hp.le]

theorem cut_scalar {r d T : ℝ} (hr : 1/4 ≤ r) (hd : d ≤ 1/2)
    (ht : 0 < T) (hg : 0 ≤ guard r d) (h : d^2 ≤ T*guard r d) :
    let p := (1/2-d)/(1-d)
    p*T+(p^2+(1-p)^2)*(r/2-T) ≤ 1/16 := by
  intro p
  apply le_of_mul_le_mul_left _ (show 0 < 16*(1-d)^2 from
    mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
  have eq : 16*(1-d)^2 * (p*T+(p^2+(1-p)^2)*(r/2-T)) =
      16*(1-d)^2*(1/16) + poly r d - 8*d*T := by
    have hh : 0<1-d := by linarith
    unfold p poly
    field_simp
    ring
  rw [eq]
  linarith only [reciprocal hr hd ht hg h]
end
end L128.Balance
#print axioms L128.Balance.cut_scalar
