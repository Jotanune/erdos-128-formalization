import CheapMeshGeometry
namespace CheapDiscount.Mesh
open Iv

def Box.lin (b:Box) (g:ℚ):Iv:=((b.r.plus b.sigma).sub (point (2*KQ))).sub ((point (2*(1-g))).times b.r)
def Box.constTerm (b:Box) (g:ℚ):Iv:=((point KQ).sub b.mu).plus ((point (1-g)).times b.r.sq)
def Box.validQuad (b:Box) (g:ℚ) : Prop :=
  let a:=KQ+1-g
  let l:=(b.lin g).l
  let c:=(b.constTerm g).l
  let t:=b.q.h
  0<a ∧ (0≤l ∧ 0≤c ∨ 2*a*t+l≤0 ∧ 0≤a*t^2+l*t+c ∨ l^2≤4*a*c)
instance (b:Box) (g:ℚ):Decidable (b.validQuad g):=by unfold Box.validQuad;infer_instance

theorem scalar_quad {a l c t z:ℝ} (ap:0<a) (z0:0≤z) (zt:z≤t)
    (mode:0≤l ∧ 0≤c ∨ 2*a*t+l≤0 ∧ 0≤a*t^2+l*t+c ∨ l^2≤4*a*c) :
    0≤a*z^2+l*z+c := by
  rcases mode with ⟨hl,hc⟩|⟨hi,hc⟩|hh
  · exact add_nonneg (add_nonneg (mul_nonneg ap.le (sq_nonneg _)) (mul_nonneg hl z0)) hc
  · have sign:a*(z+t)+l≤0:=by nlinarith only [hi,mul_nonneg ap.le (sub_nonneg.mpr zt)]
    nlinarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr zt) sign,hc]
  · have bound:=sq_nonneg (2*a*z+l)
    apply nonneg_of_mul_nonneg_right (a:=4*a) _ (by linarith)
    nlinarith only [bound,hh]

theorem variance_cert (m:Model) (b:Box) (whereAt:Located m b) (g v:ℚ)
    (pos:0<g) (cap:g≤1) (gok:b.validQuad g)
    (upper:(b.r.times b.sigma).h≤g*v) : m.V≤(v:ℝ) := by
  let r:=2*m.μ
  let s:=sig m
  have gp:0<(g:ℝ):=by exact_mod_cast pos
  have g1:(g:ℝ)≤1:=by exact_mod_cast cap
  have K:(point KQ).has (4*tPrice):=by simpa only [cast_KQ] using hp KQ
  have pK:(point (2*KQ)).has (2*(4*tPrice)):=
    by simpa only [Rat.cast_mul,Rat.cast_ofNat,cast_KQ] using hp (2*KQ)
  have pg:(point (2*(1-g))).has (2*(1-(g:ℝ))):=
    by simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_one] using hp (2*(1-g))
  have rg:(point (1-g)).has (1-(g:ℝ)):=
    by simpa only [Rat.cast_sub,Rat.cast_one] using hp (1-g)
  have lin:=hp_sub _ _ (hp_sub _ _ (hp_add _ _ whereAt.r whereAt.sigma) pK) (hp_mul _ _ pg whereAt.r)
  have con:=hp_add _ _ (hp_sub _ _ K whereAt.mu) (hp_mul _ _ rg (hp_sq _ whereAt.r))
  change (b.lin g).has (r+s-2*(4*tPrice)-2*(1-(g:ℝ))*r) at lin
  change (b.constTerm g).has (4*tPrice-m.μ+(1-(g:ℝ))*r^2) at con
  have all:=m.var (g:ℝ) g1
  change (∀ z:ℝ,0≤z → z≤quota m → 0≤4*tPrice*(1-z)^2-m.μ+(r+s)*z+(1-(g:ℝ))*(z-r)^2) → (g:ℝ)*m.V≤r*s at all
  have gr:=all (by
    intro z z0 zq
    obtain ⟨ap,mode⟩:=gok
    have ap':0<4*tPrice+1-(g:ℝ):=by rw [←cast_KQ];exact_mod_cast ap
    have mode':0≤((b.lin g).l:ℝ) ∧ 0≤((b.constTerm g).l:ℝ) ∨
       2*(4*tPrice+1-(g:ℝ))*(b.q.h:ℝ)+((b.lin g).l:ℝ)≤0 ∧
       0≤(4*tPrice+1-(g:ℝ))*(b.q.h:ℝ)^2+((b.lin g).l:ℝ)*(b.q.h:ℝ)+((b.constTerm g).l:ℝ) ∨
       ((b.lin g).l:ℝ)^2≤4*(4*tPrice+1-(g:ℝ))*((b.constTerm g).l:ℝ) := by
      rw [←cast_KQ];exact_mod_cast mode
    have h:=scalar_quad ap' z0 (zq.trans whereAt.q.2) mode'
    nlinarith only [h,con.1,mul_le_mul_of_nonneg_right lin.1 z0])
  apply le_of_mul_le_mul_left (a:=(g:ℝ)) _ gp
  apply gr.trans
  have prod:=hp_mul _ _ whereAt.r whereAt.sigma
  exact prod.2.trans (by exact_mod_cast upper)
end CheapDiscount.Mesh
#print axioms CheapDiscount.Mesh.variance_cert
