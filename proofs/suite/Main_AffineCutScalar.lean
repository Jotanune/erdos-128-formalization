import Main_SmallCutScalar
namespace SparseHalfSuite.Cuts.AffineResidual
noncomputable section

def K (t : ℝ) := 3831/100000+(169/100000)*t
def price (t : ℝ) := 9/1000+(3/8)*K t
def M (t : ℝ) := 197/2000+(3/1000)*t

theorem interpolate {t a b : ℝ} (t0 : 0≤t) (t1 : t≤1) (a0 : 0≤a) (b0 : 0≤b) :
    0≤(1-t)*a+t*b := add_nonneg (mul_nonneg (sub_nonneg.mpr t1) a0) (mul_nonneg t0 b0)

theorem density {t x j : ℝ} (t0 : 0≤t) (t1 : t≤1) (cap : j≤K t)
    (completion : j≤K t+cutEnvelope x-price t) : j≤M t*(1-x)^2 := by
  by_cases left : x≤371/1000
  · have a:=mul_nonneg (sub_nonneg.mpr left) (show 0≤1-x+629/1000 by linarith)
    have h0 : 0≤M 0*(1-x)^2-K 0 := by unfold M K;nlinarith only [a]
    have h1 : 0≤M 1*(1-x)^2-K 1 := by unfold M K;nlinarith only [a]
    have h:=interpolate t0 t1 h0 h1
    unfold M K at *;nlinarith only [h,cap]
  let F (u : ℝ):=M u*(1-x)^2-K u-cutEnvelope x+price u
  have ends : 0≤F 0 ∧ 0≤F 1 := by
    by_cases mid : x≤3/8
    · have a:=mul_nonneg (show 0≤x-371/1000 by linarith) (sub_nonneg.mpr mid)
      constructor <;> unfold F M price K <;> rw [cutEnvelope,if_pos mid,Completion.lowerEnvelope] <;> nlinarith only [a,mid,le_of_not_ge left]
    · constructor <;> unfold F M price K <;> rw [cutEnvelope,if_neg mid]
      · nlinarith only [sq_nonneg (x-3/8),le_of_not_ge mid]
      · nlinarith only [sq_nonneg (x-151/401)]
  have h:=interpolate t0 t1 ends.1 ends.2
  unfold F M price K at *
  nlinarith only [h,completion]

def N (u k : ℝ) := -(3+4*k)*u^2+(1+3*k)*u-k

theorem pure_guard {t μ : ℝ} (t0 : 0≤t) (t1 : t≤1) (cap : μ≤M t) :
    μ-4*price t+(4*price t+μ)^2/(1+4*price t)<(2*μ)^2 := by
  have m : M t≤203/2000 := by unfold M;linarith
  have lo : 9/100≤4*price t := by unfold price K;linarith
  have hi : 4*price t≤12/125 := by unfold price K;linarith
  have monotone:=mul_nonneg (sub_nonneg.mpr cap)
    (show 0≤1+3*(4*price t)-(3+4*(4*price t))*(M t+μ) by
      have prod:=mul_le_mul_of_nonneg_left (add_le_add m (cap.trans m)) (show 0≤3+4*(4*price t) by linarith)
      linarith only [prod,hi,lo])
  let a : ℝ := 16025137/200000000000
  let b : ℝ := 9247721/100000000000
  let c : ℝ := 21868579/200000000000
  let d : ℝ := 65407/500000000
  have ident : -N (M t) (4*price t)=a*(1-t)^3+3*b*t*(1-t)^2+3*c*t^2*(1-t)+d*t^3 := by
    unfold N M price K a b c d;ring
  have pos : 0 < -N (M t) (4*price t) := by
    rw [ident];unfold a b c d
    rcases lt_or_eq_of_le t0 with tp|eq
    · have : 0≤1-t := sub_nonneg.mpr t1;positivity
    · subst t;norm_num
  have guard : N μ (4*price t)<0 := by unfold N at *;nlinarith only [monotone,pos]
  have z : 0<1+4*price t := by linarith
  unfold N at guard
  rw [add_div' _ _ _ z.ne',div_lt_iff₀ z]
  nlinarith only [guard]

end
end SparseHalfSuite.Cuts.AffineResidual
#print axioms SparseHalfSuite.Cuts.AffineResidual.interpolate
#print axioms SparseHalfSuite.Cuts.AffineResidual.density
#print axioms SparseHalfSuite.Cuts.AffineResidual.pure_guard

