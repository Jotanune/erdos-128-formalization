import Main_DensityBernstein
namespace SparseHalfSuite.HeavyFibre
noncomputable section

def upper (a : ℝ) := a/(4-6*a)
def envelope (a t : ℝ) := (1/2-3*a/2+5*a^2/4)*t-2*(1-2*a)^2*t^2

theorem scalar_cap {a p h A t : ℝ} (a0 : 0≤a) (a1 : a≤2/5) (p0 : a/2≤p)
    (h1 : h≤a) (A0 : 0<A) (masses : A=1-p-h) (degree : 2*A*t≤a-p) : t≤upper a := by
  have den : 0<4-6*a:=by linarith
  apply (le_div_iff₀ den).mpr
  apply le_of_mul_le_mul_left (a:=2*A) _ (by positivity)
  have pay:=mul_le_mul_of_nonneg_right degree den.le
  have expand : 2*(1-p-a)*a-(a-p)*(4-6*a)=(2*p-a)*(2-4*a) := by ring
  nlinarith only [pay,expand,mul_nonneg (show 0≤2*p-a by linarith) (show 0≤2-4*a by linarith),
    mul_le_mul_of_nonneg_right h1 a0,congrArg (fun q=>2*q*a) masses]

theorem envelope_limit {a : ℝ} (_al : 7/20≤a) (ah : a≤2/5) : envelope a (upper a)≤1/50 := by
  let x:=2/5-a
  have x0 : 0≤x:=sub_nonneg.mpr ah
  have cube : 8-54*a+158*a^2-155*a^3=44/25+x*(155*(x-14/155)^2+114/155) := by dsimp [x];ring
  have positive : 0≤8-54*a+158*a^2-155*a^3:=by rw [cube];positivity
  have den : 0<4-6*a:=by linarith
  have identity : 1/50-envelope a (upper a)=(2-5*a)*(8-54*a+158*a^2-155*a^3)/(50*(4-6*a)^2) := by
    unfold envelope upper;field_simp;ring
  have bill:=div_nonneg (mul_nonneg (show 0≤2-5*a by linarith) positive) (show 0≤50*(4-6*a)^2 by positivity)
  linarith only [identity,bill]

theorem dense_envelope {a p h A t b : ℝ} (al : 7/20≤a) (ah : a≤2/5) (p0 : a/2≤p)
    (pp : p≤a) (_h0 : 0≤h) (h1 : h≤a) (Aeq : A=1-p-h)
    (tl : 3/16≤t) (th : t≤upper a)
    (small : h≤p → b≤(t/2-2*t^2)*(1-2*p)^2)
    (large : p<h → b≤(t/2-2*t^2)*(1-2*h)^2+(h-p)*t*A) : b≤1/50 := by
  have den : 0<4-6*a:=by linarith
  have Tcap : upper a≤1/4 := (div_le_iff₀ den).mpr (by linarith)
  have t0 : 0≤t:=by linarith
  have t1:=th.trans Tcap
  by_cases e : h≤p
  · have c : t/2-2*t^2≤3/128:=by nlinarith only [mul_nonneg (sub_nonneg.mpr tl) (show 0≤t-1/16 by linarith)]
    have sq := pow_le_pow_left₀ (show 0≤1-2*p by linarith) (show 1-2*p≤13/20 by linarith) 2
    nlinarith only [small e,mul_le_mul_of_nonneg_right c (sq_nonneg (1-2*p)),sq]
  have pay:=large (lt_of_not_ge e)
  have he : h*(1-h)≤a*(1-a):=by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1-a-h by linarith)]
  have pe : (a/2)*(1-a/2)≤p*(1-p):=by nlinarith only [mul_nonneg (sub_nonneg.mpr p0) (show 0≤1-p-a/2 by linarith)]
  have first : b≤envelope a t := by
    rw [Aeq] at pay;unfold envelope
    nlinarith only [pay,mul_le_mul_of_nonneg_left he (mul_nonneg t0 (show 0≤8*t-1 by linarith)),
      mul_le_mul_of_nonneg_left pe t0]
  have sq := pow_le_pow_left₀ (show 0≤1-2*a by linarith) (show 1-2*a≤3/10 by linarith) 2
  have K : 2*(1-2*a)^2*(upper a+t)≤9/100 :=
    (mul_le_mul_of_nonneg_left (show upper a+t≤1/2 by linarith only [t1,Tcap]) (by positivity)).trans (by nlinarith only [sq])
  have lam : 1/10≤1/2-3*a/2+5*a^2/4:=by nlinarith only [sq_nonneg (a-2/5),ah]
  apply first.trans (le_trans _ (envelope_limit al ah))
  unfold envelope
  nlinarith only [mul_nonneg (sub_nonneg.mpr th) (show 0≤1/2-3*a/2+5*a^2/4-2*(1-2*a)^2*(upper a+t) by linarith)]

theorem uniform_or_dense {a p t b : ℝ} (_a0 : 0≤a) (ah : a≤2/5) (p0 : a/2≤p) (p1 : p≤a)
    (t0 : 0≤t) (th : t≤upper a) (uniform : b≤t*(1/2-p)^2) :
    b≤1/50 ∨ (7/20<a ∧ 3/16<t) := by
  have den : 0<4-6*a:=by linarith
  have sq := pow_le_pow_left₀ (show 0≤1/2-p by linarith) (show 1/2-p≤(1-a)/2 by linarith) 2
  have U:=uniform.trans (mul_le_mul_of_nonneg_left sq t0)
  by_cases low : a≤7/20
  · left
    let x:=7/20-a
    have x0 : 0≤x:=sub_nonneg.mpr low
    have positive : 0≤4*(4-6*a)/50-a*(1-a)^2 := by
      rw [show 4*(4-6*a)/50-a*(1-a)^2=33/8000+(179/400)*x+(19/20)*x^2+x^3 by dsimp [x];ring]
      positivity
    have num:=(le_div_iff₀ den).mp th
    have one:=mul_le_mul_of_nonneg_right U den.le
    have two:=mul_le_mul_of_nonneg_right num (sq_nonneg ((1-a)/2))
    apply le_of_mul_le_mul_right (a:=4-6*a) _ den
    nlinarith only [positive,one,two]
  by_cases lt : t≤3/16
  · left
    have coarse:=pow_le_pow_left₀ (show 0≤1/2-p by linarith) (show 1/2-p≤13/40 by linarith) 2
    nlinarith only [uniform,mul_le_mul_of_nonneg_right lt (sq_nonneg (1/2-p)),coarse]
  exact Or.inr ⟨lt_of_not_ge low,lt_of_not_ge lt⟩

end
end SparseHalfSuite.HeavyFibre
#print axioms SparseHalfSuite.HeavyFibre.scalar_cap
#print axioms SparseHalfSuite.HeavyFibre.envelope_limit
#print axioms SparseHalfSuite.HeavyFibre.dense_envelope
#print axioms SparseHalfSuite.HeavyFibre.uniform_or_dense
