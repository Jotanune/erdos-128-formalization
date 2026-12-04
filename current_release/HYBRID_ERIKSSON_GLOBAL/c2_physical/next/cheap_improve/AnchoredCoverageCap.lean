import CutCoverageVariance
namespace CheapDiscount
open CheapCutTwoRoots
variable {I : Type} [Fintype I]

theorem coverage_edge_complement (p q:Law I) (A:I→I→ℝ)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tri:∀ b v z,A b v*A b z*A v z=0) (v:I) :
    q.E (fun z=>A v z*coverage p A z)≤degrees q A v*(1-coverage p A v) := by
  have pair (z:I):A v z*(coverage p A v+coverage p A z)≤A v z:=by
    have pt b:A v z*(A b v+A b z)≤A v z:=by
      rcases bit v z with x|x <;> rcases bit b v with y|y <;> rcases bit b z with h|h <;>
        have tm:=tri b v z <;> norm_num [x,y,h] at tm ⊢
    have av:=p.mono pt
    simpa only [Law.scale,Law.add,Law.const,coverage] using av
  calc q.E (fun z=>A v z*coverage p A z)
      ≤ q.E (fun z=>A v z*(1-coverage p A v)) :=q.mono fun z=>by nlinarith only [pair z]
    _ = _ := q.scaleR _ _

theorem anchored_price_cap (p q:Law I) (A:I→I→ℝ)
    (bit:∀ v z,A v z=0 ∨ A v z=1) (tri:∀ b v z,A b v*A b z*A v z=0) {c:ℝ} (v:I)
    (pos:0<degrees q A v) (half:c*degrees q A v≤q.E (fun z=>A v z*coverage p A z)) :
    coverage p A v≤1-c := by
  have bound:=half.trans (coverage_edge_complement p q A bit tri v)
  by_contra! h
  nlinarith only [bound,mul_pos (sub_pos.mpr h) pos]

theorem integrated_site_cap (ν:Law I) (d W:I→ℝ) {q t c:ℝ} (qt:q≤t)
    (w0:∀ v,0≤W v) (cap:∀ v,q≤d v → W v≤1-c) :
    ν.E (fun v=>d v*W v)≤t*ν.E W+(1-c)*ν.E (fun v=>max 0 (d v-t)) := by
  have pt v:d v*W v≤t*W v+(1-c)*max 0 (d v-t):=by
    rcases le_or_gt (d v) t with l|u
    · rw [max_eq_left (sub_nonpos.mpr l)]
      nlinarith only [mul_le_mul_of_nonneg_right l (w0 v)]
    · rw [max_eq_right (sub_nonneg.mpr u.le)]
      nlinarith only [mul_le_mul_of_nonneg_left (cap v (qt.trans u.le)) (sub_nonneg.mpr u.le)]
  simpa only [Law.add,Law.scale] using ν.mono pt
end CheapDiscount
#print axioms CheapDiscount.coverage_edge_complement
#print axioms CheapDiscount.anchored_price_cap
#print axioms CheapDiscount.integrated_site_cap

