import Main_ForestOuterCorners
import Main_ForestPureOuter
namespace SparseHalfSuite.Cuts
noncomputable section

def cornerUpper (T xl zl zh : ℝ) :=
  let lo := 4*T*(1-xl)^2
  let hi := min (2/47) (2/47+cutEnvelope xl-T)
  max ((1-zl)*lo+zl*hi) ((1-zh)*lo+zh*hi)

theorem lerp_above {a b l u t : ℝ} (low : l≤t) (high : t≤u) :
    (1-t)*a+t*b≤max ((1-l)*a+l*b) ((1-u)*a+u*b) := by
  rcases le_total a b with h|h
  · apply le_trans _ (le_max_right _ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr h)]
  · apply le_trans _ (le_max_left _ _)
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h)]

theorem shore_energy_enclosure {T x z xl xh zl zh : ℝ}
    (tp : 0≤T) (x₀ : 1/3≤xl) (x₁ : xl≤x) (x₂ : x≤xh) (x₃ : xh≤1/2)
    (z₀ : 0≤z) (z₁ : zl≤z) (z₂ : z≤zh) (z₃ : z≤1) :
    cornerJ T xh zl zh≤shoreJ T x z ∧ shoreJ T x z≤cornerUpper T xl zl zh := by
  let j (v : ℝ) := 4*T*(1-v)^2
  let u (v : ℝ) := min (2/47) (2/47+cutEnvelope v-T)
  have antij (a b : ℝ) (ab : a≤b) (b1 : b≤1) : j b≤j a := by
    have d := mul_self_le_mul_self (sub_nonneg.mpr b1) (show 1-b≤1-a by linarith)
    dsimp [j];nlinarith only [mul_le_mul_of_nonneg_left d (show 0≤4*T by linarith)]
  have antiu (a b : ℝ) (ab : a≤b) (a0 : 1/3≤a) : u b≤u a :=
    min_le_min_left _ (by linarith only [envelope_decreasing a0 ab])
  have eq : shoreJ T x z=(1-z)*j x+z*u x := by dsimp [shoreJ,j,u];ring
  rw [eq]
  refine ⟨(lerp_between z₁ z₂).trans ?_,le_trans ?_ (lerp_above z₁ z₂)⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (antij x xh x₂ (by linarith)) (sub_nonneg.mpr z₃))
      (mul_le_mul_of_nonneg_left (antiu x xh x₂ (x₀.trans x₁)) z₀)
  · exact add_le_add (mul_le_mul_of_nonneg_left (antij xl x x₁ (by linarith)) (sub_nonneg.mpr z₃))
      (mul_le_mul_of_nonneg_left (antiu xl x x₁ x₀) z₀)

theorem pure_corner_excludes {T x z i L xl xh zl zh : ℝ}
    (phys : ForestOuter T x z i L) (pure : PureOuter T x z) (tp : 0≤T)
    (x₀ : 1/3≤xl) (x₁ : xl≤x) (x₂ : x≤xh) (x₃ : xh≤1/2)
    (z₀ : 0≤z) (z₁ : zl≤z) (z₂ : z≤zh) (z₃ : z≤1) :
    let low := max (4*T) (cornerJ T xh zl zh/(1-xl)^2)
    let high := cornerUpper T xl zl zh/(1-xh)^2
    high-4*T+(4*T+high)^2/(1+4*T)<(2*low)^2 → T≤xh*(1-xh)*high := by
  intro low high gap
  let μ := shoreJ T x z/(1-x)^2
  have y0 : 0<1-xh := by linarith only [x₃]
  have y1 : 0<1-x := by linarith only [x₂,y0]
  have den := pow_pos y1 2
  have k : 0≤4*T := by linarith
  have jm := phys.2.2.2.1
  have jp : 0≤shoreJ T x z := (mul_nonneg k (sq_nonneg _)).trans jm
  obtain ⟨lc,uc⟩:=shore_energy_enclosure tp x₀ x₁ x₂ x₃ z₀ z₁ z₂ z₃
  have lo : low≤μ := max_le ((le_div_iff₀ den).mpr jm)
    (div_le_div₀ jp lc den (pow_le_pow_left₀ y1.le (by linarith only [x₁]) 2))
  have hi : μ≤high := div_le_div₀ (jp.trans uc) uc (pow_pos y0 2) (pow_le_pow_left₀ y0.le (by linarith only [x₂]) 2)
  have l0 : 0≤low := k.trans (le_max_left _ _)
  have m0 := l0.trans lo
  have a := pow_le_pow_left₀ (add_nonneg k m0) (add_le_add_left hi (4*T)) 2
  have tail := div_le_div_of_nonneg_right a (show 0≤1+4*T by linarith)
  have m := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) l0) (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ)≤2)) 2
  have guard : μ-4*T+(4*T+μ)^2/(1+4*T)<(2*μ)^2 := by linarith only [hi,tail,gap,m]
  have cost := pure guard
  have inc : x*(1-x)≤xh*(1-xh) := by nlinarith only [mul_nonneg (sub_nonneg.mpr x₂) (show 0≤1-x-xh by linarith only [x₂,x₃])]
  exact cost.trans (mul_le_mul inc hi m0 (mul_nonneg (by linarith only [x₀,x₁,x₂]) y0.le))
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.lerp_above
#print axioms SparseHalfSuite.Cuts.shore_energy_enclosure
#print axioms SparseHalfSuite.Cuts.pure_corner_excludes
