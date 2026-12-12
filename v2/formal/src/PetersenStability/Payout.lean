import PetersenStability.Payment

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem price_arithmetic {l D A s : ℝ} (hD : 0≤D) (ha : 0≤A) (hs : 0≤ s)
    (hu : A+s≤203/2000000) (hl : l≤1/4) :
    (A^2+s^2)/2+(A+s)/2*((A+s)+22*D) + l*A^2/2 -
    (3/10000)*(A+s) - (1/12-3/200)*D ≤ -(A+s)/6000-D/15 := by
  have E:=mul_le_mul_of_nonneg_right hl (sq_nonneg A)
  have L:=mul_le_mul_of_nonneg_right hu (add_nonneg ha hs)
  have H:=mul_le_mul_of_nonneg_right hu hD
  linarith only [E,L,H,ha,hs,hD,mul_nonneg ha hs,sq_nonneg s]

namespace Plan

variable (p : Plan G w)


theorem earnings (l : Bool) :
    p.errors+lambda l*p.totalDiff^2/2 -
    (3/10000)*p.totalErr - (1/12-3/200)*p.holes ≤ -p.totalErr/6000-p.holes/15 :=
  price_arithmetic p.hole_nn p.err_nn p.left_nn p.err_bound (lambda_bounds l).2

theorem compare (s : Fin 5) (S : Set V) (l : Bool)
    (hC : lambda l*(3/100+part (away s) p.delta/10-p.totalDiff^2/2-
      p.missing (away s)+p.colourPrice s S)≤lambda l*cut G w) :
    beta G w - lambda l*cut G w ≤
      1/50-3/100*lambda l-p.totalErr/6000-p.holes/15 := by
  have H:=p.average_trial s l
  have D:=p.total_gain s l
  have L:=p.outsider_price s S l
  have A:=p.refund s l
  have E:=p.earnings l
  unfold tollSum at H
  unfold totalErr at E ⊢
  linarith only [H,D,L,A,E,hC]

theorem unpenalized :
    beta G w ≤1/50-p.totalErr/6000-p.holes/15 := by
  have H:=p.compare 0 ∅ false (by simp [lambda])
  simpa only [lambda,Bool.false_eq_true,if_false,mul_zero,zero_mul,sub_zero] using H

theorem penalized :
    beta G w-cut G w/4 ≤1/50-3/400-p.totalErr/6000-p.holes/15 := by
  rcases le_total (cut G w) (3/100) with h|h
  · obtain ⟨s,S,hs,hc⟩:=p.stellar h
    have H:=p.compare s S true (mul_le_mul_of_nonneg_left (p.cut_below s S hs hc) (lambda_bounds true).1)
    simp only [lambda,if_true] at H
    linarith only [H]
  linarith only [p.unpenalized,h]

theorem interval {l : ℝ} (hl : 0≤l) (hu : l≤1/4) :
    beta G w-l*cut G w ≤1/50-3/100*l-p.totalErr/6000-p.holes/15 := by
  have E:=mul_le_mul_of_nonneg_left p.unpenalized (show 0≤1-4*l by linarith only [hu])
  have F:=mul_le_mul_of_nonneg_left p.penalized (show 0≤4*l by linarith only [hl])
  linarith only [E,F]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.price_arithmetic
#print axioms L128.PetersenStability.Plan.earnings
#print axioms L128.PetersenStability.Plan.unpenalized
#print axioms L128.PetersenStability.Plan.penalized
#print axioms L128.PetersenStability.Plan.interval

