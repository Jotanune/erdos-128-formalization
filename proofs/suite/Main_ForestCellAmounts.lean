import Main_ForestCommonCut
import Main_ForestDirectInterval
namespace SparseHalfSuite.Cuts
noncomputable section

/-- Rational lower value for the degree-biased Gram discount on an entire
closed cell of the minimum residual. -/
theorem purity_cell_lower {r l u m m₀ m₁ J D : ℝ} (j0 : 0≤J) (sep : 6*J<l)
    (room : 2*J<D) (lo : l≤r) (hi : r≤u)
    (ml : m₀≤m) (mh : m≤m₁) (small : m₁≤J) :
    2*(l-2*m₁-4*J)^2/(u*(1-2*m₀/D))≤2*(r-2*m-4*J)^2/(r*(1-2*m/D)) := by
  have lp : 0<l := by linarith only [sep,j0]
  have dp : 0<D := by linarith only [room,j0]
  have left : 0<1-2*m/D := sub_pos.mpr ((div_lt_one dp).mpr (by linarith only [room,mh,small]))
  have right : 1-2*m/D≤1-2*m₀/D := sub_le_sub_left (div_le_div_of_nonneg_right (by linarith only [ml]) dp.le) _
  have den := mul_le_mul hi right left.le ((lp.trans_le lo).trans_le hi).le
  have pos := mul_pos (lp.trans_le lo) left
  have lower : 0≤l-2*m₁-4*J := by linarith only [sep,small]
  have square := mul_self_le_mul_self lower (show l-2*m₁-4*J≤r-2*m-4*J by linarith only [mh,lo])
  exact div_le_div₀ (by positivity) (by nlinarith only [square]) pos den

/-- The ceiling for the small-shore interior keeps the same residual
minimum as the Gram bound, even if the estimated slope changes sign. -/
theorem interior_cell_upper {a A B xD J m m₀ : ℝ} (m0 : 0≤m₀) (ml : m₀≤m) (mj : m≤J)
    (mass : a≤A) (degree : 2*a≤xD) (diam : xD≤B) :
    2*a*m+xD*(J-m)≤B*J+min 0 (2*A-B)*m₀ := by
  have lose := mul_le_mul_of_nonneg_right diam (sub_nonneg.mpr mj)
  have slope := sub_nonpos.mpr (degree.trans diam)
  have choose := mul_le_mul_of_nonpos_left ml slope
  have bound : 2*a-B≤min 0 (2*A-B) := le_min slope (by linarith only [mass])
  have endpoint := mul_le_mul_of_nonneg_right bound m0
  linarith only [lose,choose,endpoint]

theorem signed_cell_discount {mass lo hi saving bound : ℝ} (nn : 0≤mass)
    (left : lo≤mass) (right : mass≤hi) (valid : bound≤saving) :
    lo*max 0 bound+hi*min 0 bound≤mass*saving := by
  apply le_trans _ (mul_le_mul_of_nonneg_left valid nn)
  rcases le_total 0 bound with hp|hn
  · rw [max_eq_right hp,min_eq_left hp,mul_zero,add_zero];exact mul_le_mul_of_nonneg_right left hp
  · rw [max_eq_left hn,min_eq_right hn,mul_zero,zero_add];exact mul_le_mul_of_nonpos_right right hn

theorem capped_charge_vertex {T P p u z : ℝ} (pos : 0<T) (p0 : 0≤P) (less : p≤P)
    (z0 : 0≤z) (zu : z≤u) :
    p*z-2*T*z^2≤P*(min u (P/(4*T)))-2*T*(min u (P/(4*T)))^2 := by
  have up : 0≤u := z0.trans zu
  have t2 : 0<2*T := by positivity
  have cap := vertex_max (a:=2*T) (b:=P) t2 z0 zu
  have ident : vertexOn 0 u (P/(2*(2*T)))=min u (P/(4*T)) := by
    unfold vertexOn;rw [show 2*(2*T)=4*T by ring,max_eq_right (le_min up (div_nonneg p0 (by positivity)))]
  dsimp only at cap;rw [ident] at cap
  linarith only [mul_le_mul_of_nonneg_right less z0,cap]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.purity_cell_lower
#print axioms SparseHalfSuite.Cuts.interior_cell_upper
#print axioms SparseHalfSuite.Cuts.signed_cell_discount
#print axioms SparseHalfSuite.Cuts.capped_charge_vertex
