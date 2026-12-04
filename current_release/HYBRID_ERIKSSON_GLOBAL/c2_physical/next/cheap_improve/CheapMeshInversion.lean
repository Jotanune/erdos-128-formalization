import CheapMeshQuadratic
namespace CheapDiscount.Mesh
open Iv

/-- Invert a quadratic majorization above its increasing root. -/
theorem inverse_quadratic {x u j v:ℝ} (_j0:0≤j) (_ju:j≤u)
    (slope:v≤2*(u-j)) (threshold:v*u≤(u-j)^2) (constraint:(x-j)^2≤v*x) : x≤u := by
  by_contra! h
  have pos:=mul_pos (sub_pos.mpr h) (show 0<x+u-2*j-v by linarith only [slope,h])
  nlinarith only [pos,threshold,constraint]

theorem local_shortfall (m:Model) (b:Box) (loc:Located m b) {V η:ℚ}
    (cap:m.V≤(V:ℝ)) (nn:0≤η) (ord:0≤b.r.l-b.q.h) (p:V≤4*η*(η+b.r.l-b.q.h)) :
    m.η≤(η:ℝ) := by
  have hi:(V:ℝ)≤4*(η:ℝ)*((η:ℝ)+(b.r.l:ℝ)-(b.q.h:ℝ)):=by exact_mod_cast p
  have v0:0≤(η:ℝ):=by exact_mod_cast nn
  have l0:0≤(b.r.l:ℝ)-(b.q.h:ℝ):=by exact_mod_cast ord
  have j:(b.r.l:ℝ)-(b.q.h:ℝ)≤2*m.μ-quota m:=sub_le_sub loc.r.1 loc.q.2
  have h:=m.tail
  change (2*m.η+2*m.μ-quota m)^2≤(2*m.μ-quota m)^2+m.V at h
  by_contra! large
  have aa:=mul_pos (sub_pos.mpr large) (show 0<m.η+(η:ℝ)+((b.r.l:ℝ)-(b.q.h:ℝ)) by linarith)
  have jj:=mul_le_mul_of_nonneg_left j m.η0
  nlinarith only [aa,cap,hi,h,jj]

theorem local_means (m:Model) (b:Box) (loc:Located m b) {V a:ℚ}
    (cap:m.V≤(V:ℝ)) (nn:0≤a) (a1:a≤1) (r0:0≤b.r.l)
    (ck:V≤(b.r.l^2+V)*a^2) : m.L≤(1+(a:ℝ))/2 ∧ m.B≤(a:ℝ) := by
  have hi:(V:ℝ)≤((b.r.l:ℝ)^2+(V:ℝ))*(a:ℝ)^2:=by exact_mod_cast ck
  have rlo:0≤(b.r.l:ℝ):=by exact_mod_cast r0
  have a0:0≤(a:ℝ):=by exact_mod_cast nn
  have ha:(a:ℝ)≤1:=by exact_mod_cast a1
  apply m.meanBias a a0
  have hs:(a:ℝ)^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤1+(a:ℝ) by linarith)]
  have scale:=mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr hs)
  have rmon:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rlo loc.r.1 2) (sq_nonneg (a:ℝ))
  nlinarith only [hi,scale,rmon]

theorem local_edge (m:Model) (b:Box) (loc:Located m b) {V D U:ℚ}
    (cap:m.V≤(V:ℝ)) (dc:m.D≤(D:ℝ)) (r0:0≤b.r.l)
    (ck:D≤U ∨ b.r.h*D≤U ∧ V≤2*(U-b.r.h*D) ∧ V*U≤(U-b.r.h*D)^2) :
    m.E≤(U:ℝ) := by
  rcases ck with go|⟨up,sl,cc⟩
  · exact m.Ele.trans (dc.trans (by exact_mod_cast go))
  · let J:ℝ:=(b.r.h:ℝ)*(D:ℝ)
    have rl:0≤(b.r.l:ℝ):=by exact_mod_cast r0
    have d0:0≤(D:ℝ):=m.D0.trans dc
    have rh:0≤(b.r.h:ℝ):=(rl.trans loc.r.1).trans loc.r.2
    have j0:0≤J:=mul_nonneg rh d0
    have ju:J≤(U:ℝ):=by dsimp only [J];exact_mod_cast up
    have jsl:(V:ℝ)≤2*((U:ℝ)-J):=by dsimp only [J];exact_mod_cast sl
    have thr:(V:ℝ)*(U:ℝ)≤((U:ℝ)-J)^2:=by dsimp only [J];exact_mod_cast cc
    have rd:2*m.μ*m.D≤J:=mul_le_mul loc.r.2 dc m.D0 rh
    by_cases small:m.E≤J
    · exact small.trans ju
    · apply inverse_quadratic j0 ju jsl thr
      have s:=pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge small)) (sub_le_sub_left rd m.E) 2
      exact s.trans (m.covariance.trans (mul_le_mul_of_nonneg_right cap m.E0))

theorem local_spectral (m:Model) (b:Box) (loc:Located m b) {V a N B:ℚ}
    (cap:m.V≤(V:ℝ)) (sup:m.B≤(a:ℝ)) (rp:0<b.r.l)
    (ck:a≤B ∨ 0≤B ∧ 4/27≤N ∧ V/b.r.l^2≤2*(N-4/27) ∧ V/b.r.l^2*N≤(N-4/27)^2 ∧ V*N≤(b.r.l*B)^2) :
    m.B≤(B:ℝ) := by
  rcases ck with go|⟨b0,nMin,sl,cc,sq⟩
  · exact sup.trans (by exact_mod_cast go)
  · have bnn:0≤(B:ℝ):=by exact_mod_cast b0
    have u:0<(b.r.l:ℝ):=by exact_mod_cast rp
    have lift:(4:ℝ)/27=(((4:ℚ)/27):ℝ):=by norm_num
    have floor:(4:ℝ)/27≤(N:ℝ):=by rw [lift];exact_mod_cast nMin
    have nbig:m.n≤(N:ℝ):=by
      by_cases small:m.n≤4/27
      · exact small.trans floor
      · apply inverse_quadratic (by norm_num : (0:ℝ)≤4/27) floor (v:=(V:ℝ)/(b.r.l:ℝ)^2)
          (by rw [lift];exact_mod_cast sl) (by rw [lift];exact_mod_cast cc)
        have g:=m.spectral2 (le_of_not_ge small)
        have rscale:=pow_le_pow_left₀ (mul_nonneg u.le (sub_nonneg.mpr (le_of_not_ge small))) (mul_le_mul_of_nonneg_right loc.r.1 (sub_nonneg.mpr (le_of_not_ge small))) 2
        have h:=rscale.trans (g.trans (mul_le_mul_of_nonneg_right cap m.n0))
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos u)).mpr;nlinarith only [h]
    by_cases neg:m.B≤0
    · exact neg.trans bnn
    · have h:=m.spectral1 (le_of_not_ge neg)
      have vv:=mul_le_mul cap nbig m.n0 (m.V0.trans cap)
      have s':(V:ℝ)*(N:ℝ)≤((b.r.l:ℝ)*(B:ℝ))^2:=by exact_mod_cast sq
      have ub:=h.trans (vv.trans s')
      by_contra! no
      have m0:0≤2*m.μ:=(u.le.trans loc.r.1)
      have strict: (b.r.l:ℝ)*(B:ℝ)<2*m.μ*m.B:=(mul_lt_mul_of_pos_left no u).trans_le (mul_le_mul_of_nonneg_right loc.r.1 (le_of_not_ge neg))
      nlinarith only [ub,mul_pos (sub_pos.mpr strict) (show 0<2*m.μ*m.B+(b.r.l:ℝ)*(B:ℝ) by linarith only [strict,mul_nonneg u.le bnn])]
end CheapDiscount.Mesh
#print axioms CheapDiscount.Mesh.local_spectral

