import Main_ForestPureOuter
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section

def quadraticPeak (a b l u : ℝ):=max l (min u (b/(2*a)))

theorem quadratic_peak (a b k l u s : ℝ) (positive : 0<a) (left : l≤s) (right : s≤u):
    -a*s^2+b*s-k≤ -a*(quadraticPeak a b l u)^2+b*(quadraticPeak a b l u)-k:=by
  let v:=b/(2*a)
  have slope:2*a*v=b:=by dsimp only [v];field_simp
  have value (w : ℝ) : -a*w^2+b*w-k= -a*(w-v)^2+a*v^2-k:=by rw [←slope];ring
  rw [value s,value (quadraticPeak a b l u)]
  unfold quadraticPeak
  change -a*(s-v)^2+a*v^2-k≤ -a*(max l (min u v)-v)^2+a*v^2-k
  have order:=left.trans right
  rcases le_or_gt v l with small|large
  · rw [min_eq_right (small.trans order),max_eq_left small]
    nlinarith only [mul_nonneg positive.le (mul_nonneg (sub_nonneg.mpr left) (show 0≤s+l-2*v by linarith))]
  · rcases le_or_gt v u with mid|big
    · rw [min_eq_right mid,max_eq_right large.le]
      nlinarith only [mul_nonneg positive.le (sq_nonneg (s-v))]
    · rw [min_eq_left big.le,max_eq_right order]
      nlinarith only [mul_nonneg positive.le (mul_nonneg (sub_nonneg.mpr right) (show 0≤2*v-u-s by linarith))]

theorem pure_price_criterion {T μ : ℝ} (t : 0≤T) :
    μ-4*T+(4*T+μ)^2/(1+4*T)<(2*μ)^2 ↔
      -(3+16*T)*μ^2+(1+12*T)*μ-4*T<0:=by
  have den : 0<1+4*T:=by linarith
  rw [show (μ-4*T+(4*T+μ)^2/(1+4*T)<(2*μ)^2) ↔
      (4*T+μ)^2/((1+4*T))<(2*μ)^2-(μ-4*T) by constructor <;> intro h <;> linarith only [h]]
  rw [div_lt_iff₀ den]
  constructor <;> intro g <;> nlinarith only [g]

/-- A strictly negative maximum over the whole initial moment interval
activates the pure-purchase inequality at every physical point of the box. -/
theorem improved_shore_floor {T x z l u hmax : ℝ} (t : 0≤T) (xp : 0<x) (xh : x<1/2)
    (lo : l≤shoreJ T x z/(1-x)^2) (hi : shoreJ T x z/(1-x)^2≤u)
    (price : x/(1-x)≤hmax) (pure : PureOuter T x z)
    (guard :
      let v:=quadraticPeak (3+16*T) (1+12*T) l u;
      -(3+16*T)*v^2+(1+12*T)*v-4*T<0) :
    T/hmax≤shoreJ T x z:=by
  let μ:=shoreJ T x z/(1-x)^2
  have a : 0<3+16*T:=by linarith
  have b:=quadratic_peak (3+16*T) (1+12*T) (4*T) l u μ a lo hi
  have negative : -(3+16*T)*μ^2+(1+12*T)*μ-4*T<0:=lt_of_le_of_lt b guard
  have base:=pure ((pure_price_criterion t).mpr negative)
  change T≤x*(1-x)*μ at base
  have yp : 0<1-x:=by linarith
  have hp:=div_pos xp yp
  have prod : x*(1-x)*μ=x/(1-x)*shoreJ T x z:=by dsimp only [μ];field_simp;ring
  rw [prod] at base
  have non : 0≤shoreJ T x z:=by
    by_contra! neg
    exact (mul_neg_of_pos_of_neg hp neg).not_ge (t.trans base)
  exact (div_le_iff₀ (hp.trans_le price)).mpr
    (by simpa only [mul_comm] using base.trans (mul_le_mul_of_nonneg_right price non))

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.quadratic_peak
#print axioms SparseHalfSuite.ColoredCuts.pure_price_criterion
#print axioms SparseHalfSuite.ColoredCuts.improved_shore_floor
