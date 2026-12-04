import Main_ForestPanelParameters
namespace SparseHalfSuite.Cuts
noncomputable section

/-- All entries are scalar bounds on the observed cut. The direction of each
endpoint agrees with its role in the cost inequality. -/
structure PanelDomain (d : PanelParameters) (z : CutAmounts) : Prop extends PanelRange d z where
  residual : (d.base.J:ℝ)=z.J
  capacity : (d.base.dmax:ℝ)=z.D
  pure : 6*(d.base.J:ℝ)<d.base.rlo
  room : 2*(d.base.J:ℝ)<d.base.dmax
  rMin : (d.base.rlo:ℝ)≤z.r
  rMax : z.r≤d.base.rhi
  interior : z.a≤d.base.Aupper
  ceiling : z.x*z.Dx≤d.base.degreeCost
  xMax : z.x≤d.base.xhi
  yMax : z.y≤d.base.yhi
  productMin : (d.base.xloylo:ℝ)≤z.x*z.y
  productMax : z.x*z.y≤d.base.xhiyhi
  cross : z.x*z.y*z.L≤d.base.cross
  bias : z.H≤d.base.bias
  price : max 0 (z.P-4*z.t)≤d.base.price
  minimum : (d.costLo:ℝ) ≤ z.i
  targetPos : 0<(d.target:ℝ)
  target : (d.target:ℝ)≤z.t

theorem panel_charge_mono (b : DegreeCell) {t v : ℝ} (pos : 0<t) (order : t≤v) (price : 0≤b.price) :
    b.price*b.skew v-2*v*(b.skew v)^2 ≤ b.price*b.skew t-2*t*(b.skew t)^2 := by
  let cap:=min 1 (b.yhi*b.imbalance+b.xhi*b.bias)
  have vn : 0≤b.price/(4*v):=div_nonneg price (by linarith)
  have tn : 0≤b.price/(4*t):=div_nonneg price (by linarith)
  by_cases ok : 0≤cap
  · have m := capped_charge_vertex pos price le_rfl (le_min ok vn) (min_le_left cap (b.price/(4*v)))
    have more:=mul_le_mul_of_nonneg_right order (sq_nonneg (b.skew v))
    change b.price*b.skew v-2*t*(b.skew v)^2≤b.price*b.skew t-2*t*(b.skew t)^2 at m
    linarith only [m,more]
  · have c := le_of_not_ge ok
    change b.price*(min cap _)-2*v*(min cap _)^2≤b.price*(min cap _)-2*t*(min cap _)^2
    rw [min_eq_left (c.trans vn),min_eq_left (c.trans tn)]
    linarith only [mul_le_mul_of_nonneg_right order (sq_nonneg cap)]

theorem rational_degree_grid (d : PanelParameters) (z : CutAmounts) (fit : PanelDomain d z)
    (n : ℕ) (np : 0<n) (rows : ∀ k : Fin n,d.passes n k=true) : DegreeGrid z := by
  intro m M m0 mj _ unit plain correct
  obtain ⟨k,ml,mh⟩:=equal_panel_cover np m0 mj
  let b := d.panel n k
  have endpoints : (b.mlo:ℝ)=z.J*(k.val:ℝ)/n ∧ (b.mhi:ℝ)=z.J*((k.val:ℝ)+1)/n := by
    dsimp only [b,PanelParameters.panel];push_cast;rw [fit.residual];exact ⟨rfl,rfl⟩
  have den : 0<(n:ℝ) := by exact_mod_cast np
  have left : (b.mlo:ℝ)≤m := endpoints.1.trans_le ml
  have right : m≤(b.mhi:ℝ) := mh.trans_eq endpoints.2.symm
  have jn := m0.trans mj
  have left0 : 0≤(b.mlo:ℝ) := by rw [endpoints.1];exact div_nonneg (mul_nonneg jn (Nat.cast_nonneg _)) den.le
  have endJ : (b.mhi:ℝ)≤z.J := by
    rw [endpoints.2,div_le_iff₀ den]
    exact mul_le_mul_of_nonneg_left (show (k.val:ℝ)+1≤(n:ℝ) by exact_mod_cast k.isLt) jn
  obtain ⟨mean,active⟩:=panel_signed_mean d z fit.toPanelRange left0 left unit plain correct
  have check := rows k
  change (decide (d.qHi<d.restLo ∧ d.tip b.mlo<2*d.densityLo-1) || b.terminal d.costLo d.target)=true at check
  have terminal : b.terminal d.costLo d.target=true := by simpa [active] using check
  have bill := rational_panel_terminal b d.costLo d.target terminal fit.minimum
  have price : 0≤b.lift.price := (le_max_left 0 (z.P-4*z.t)).trans fit.price
  have monotone:=panel_charge_mono b.lift fit.targetPos fit.target price
  refine ⟨b.lift,?_,bill.imp_right (fun pay=>by linarith only [monotone,pay,fit.target])⟩
  exact ⟨fit.residual,fit.capacity,fit.pure,fit.room,fit.rMin,fit.rMax,left0,left,right,
    endJ.trans_eq fit.residual.symm,fit.interior,fit.ceiling,fit.xMax,fit.yMax,fit.productMin,
    fit.productMax,fit.cross,mean,fit.bias,fit.price⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.panel_charge_mono
#print axioms SparseHalfSuite.Cuts.rational_degree_grid
