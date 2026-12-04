import CheapIntervals
namespace CheapDiscount
namespace Mesh
open Iv

def IQ:ℚ:=1/25
def TQ:ℚ:=2397/100000
def KQ:ℚ:=4*TQ
def MQ:ℚ:=203/2000
@[simp] theorem cast_TQ:(TQ:ℝ)=tPrice:=by norm_num [TQ,tPrice]
@[simp] theorem cast_KQ:(KQ:ℝ)=4*tPrice:=by norm_num [KQ,TQ,tPrice]

structure Box where
  x : Iv
  f : Iv
  deriving Repr
def Box.y (b:Box):Iv:=(point 1).sub b.x
def Box.k (b:Box):Iv:=(point (1/2)).sub b.x
def Box.q (b:Box):Iv:=b.k.divide b.y
def Box.p (b:Box):Iv:=(point 1).sub b.q
def Box.rawPhi (b:Box):Iv:=
  (point (3/125-TQ)).sub (((b.x.sub (point (2/5))).sq).times ((b.x.times (point (1/2))).plus (point (3/20))))
def Box.phi (b:Box):Iv:=⟨max 0 b.rawPhi.l,b.rawPhi.h⟩
def Box.loss (b:Box):Iv:=(b.f.times b.phi).divide b.x
def Box.mu (b:Box):Iv:=
  ((((point IQ).plus ((b.x.times b.k).times (point (1/2)))).sub (point TQ)).sub b.loss).divide b.y.sq |>.clamp KQ MQ
def Box.r (b:Box):Iv:=(point 2).times b.mu
def Box.sigma (b:Box):Iv:=(((point 1).sub b.f).times b.phi).divide (b.y.sq.times b.k)
def Box.c (b:Box):Iv:=(point (1/2)).sub (b.loss.divide (b.x.times b.k))
def Box.small (b:Box):Prop :=
  0<b.x.l ∧ 0<b.y.l ∧ 0<b.y.sq.l ∧ 0<(b.y.sq.times b.k).l ∧ 0<(b.x.times b.k).l
instance (b:Box):Decidable b.small:=by unfold Box.small;infer_instance

noncomputable def ph (m:Model):ℝ:=3/125-tPrice-(m.x-2/5)^2*(m.x/2+3/20)
noncomputable def loss (m:Model):ℝ:=m.f*ph m/m.x
noncomputable def quota (m:Model):ℝ:=(1/2-m.x)/(1-m.x)
noncomputable def sig (m:Model):ℝ:=(1-m.f)*ph m/((1-m.x)^2*(1/2-m.x))
noncomputable def anchor (m:Model):ℝ:=1/2-loss m/(m.x*(1/2-m.x))
theorem rawPhi_has (m:Model) (b:Box) (x:b.x.has m.x) : b.rawPhi.has (ph m) := by
  have two: (point (2/5)).has (2/5:ℝ):=by norm_num [point,has]
  have half: (point (1/2)).has (1/2:ℝ):=by norm_num [point,has]
  have k: (point (3/20)).has (3/20:ℝ):=by norm_num [point,has]
  have t: (point (3/125-TQ)).has (3/125-tPrice:ℝ):=by simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,cast_TQ] using hp (3/125-TQ)
  have tail:=hp_mul _ _ (hp_sq _ (hp_sub _ _ x two)) (hp_add _ _ (hp_mul _ _ x half) k)
  simpa only [ph,Box.rawPhi,div_eq_mul_inv,one_mul] using hp_sub _ _ t tail

structure Located (m:Model) (b:Box) : Prop where
  x : b.x.has m.x
  f : b.f.has m.f
  y : b.y.has (1-m.x)
  k : b.k.has (1/2-m.x)
  q : b.q.has (quota m)
  p : b.p.has (1-quota m)
  l : b.loss.has (loss m)
  mu : b.mu.has m.μ
  r : b.r.has (2*m.μ)
  sigma : b.sigma.has (sig m)
  c : b.c.has (anchor m)

theorem locate (m:Model) (b:Box) (small:b.small) (x:b.x.has m.x) (f:b.f.has m.f) :
    Located m b := by
  obtain ⟨px,py,py2,pyk,pxk⟩:=small
  have one: (point 1).has (1:ℝ):=by norm_num [point,has]
  have half: (point (1/2)).has (1/2:ℝ):=by norm_num [point,has]
  have i0: (point IQ).has (1/25:ℝ):=by norm_num [IQ,point,has]
  have tt: (point TQ).has tPrice:=by simpa only [cast_TQ] using hp TQ
  have y:=hp_sub _ _ one x
  have k:=hp_sub _ _ half x
  have q:=hp_div _ _ k y py
  have raw:=rawPhi_has m b x
  have phi:b.phi.has (ph m):=by
    simp only [Box.phi,has,Rat.cast_max,Rat.cast_zero];exact ⟨max_le m.letPh raw.1,raw.2⟩
  have el:=hp_div _ _ (hp_mul _ _ f phi) x px
  change b.loss.has (loss m) at el
  have j:=hp_sub _ _ (hp_sub _ _ (hp_add _ _ i0 (hp_mul _ _ (hp_mul _ _ x k) half)) tt) el
  have mu:=hp_div _ _ j (hp_sq _ y) py2
  have yp:0<1-m.x:=by linarith only [m.xh]
  have meq:m.μ=(1/25+m.x*(1/2-m.x)*(1/2)-tPrice-loss m)/(1-m.x)^2:=by
    apply (eq_div_iff ((sq_pos_of_pos yp).ne')).mpr
    have e:=m.shore.1
    change (1-m.x)^2*m.μ=1/25+m.x*(1/2-m.x)/2-tPrice-loss m at e
    linarith only [e]
  rw [←meq] at mu
  have mu':b.mu.has m.μ:=hp_clamp _ mu (by simpa only [cast_KQ] using m.muLow)
    (by norm_num only [MQ,Rat.cast_div,Rat.cast_ofNat];exact m.muHigh)
  have two: (point 2).has (2:ℝ):=by norm_num [point,has]
  exact ⟨x,f,y,k,q,hp_sub _ _ one q,el,mu',hp_mul _ _ two mu',
    hp_div _ _ (hp_mul _ _ (hp_sub _ _ one f) phi) (hp_mul _ _ (hp_sq _ y) k) pyk,
    hp_sub _ _ half (hp_div _ _ el (hp_mul _ _ x k) pxk)⟩
end Mesh
end CheapDiscount
#print axioms CheapDiscount.Mesh.locate


