import RootBias
import RootConcentration
namespace CheapCutTwoRoots
variable {I : Type} [Fintype I]

theorem anchored_integral (p q : Law I) (A:I→I→ℝ) (sy:∀ v z,A v z=A z v)
    (a0:∀ v z,0≤A v z) (a1:∀ v z,A v z≤1) {r x j i t:ℝ}
    (xlo:xl≤x) (xhi:x≤xh) (rlo:rl≤r) (density:E2 q A=r) (quota:t*(1-x)=1/2-x)
    (buy:T/x-1/25≤T-(i-j)) (pl:q.E (fun v=>if degrees q A v≤t then (1:ℝ) else 0)≤pCap)
    (dev:q.E (fun v=>|degrees q A v-r|)≤epsCap)
    (site:∀ v,t<degrees q A v → (T-(i-j))*degrees q A v≤x*(1/2-x)*q.E (fun z=>A v z*coverage p A z)) :
    lCap≤q.E (coverage p A) := by
  let d:=degrees q A
  let W:=coverage p A
  let L:=q.E W
  let δ:=T-(i-j)
  let a:=T/xh-1/25
  let k:=1/2-x
  let D:=xl*(1/2-xl)
  let hi:=(1/2-xl)/(1-xh)
  have xp:0<x := lt_of_lt_of_le (by norm_num [xl]) xlo
  have yp:0<1-x := by dsimp [xh] at xhi;linarith
  have kp:0<k := by dsimp [k];dsimp [xh] at xhi;linarith
  have xk:0≤x*k := mul_nonneg xp.le kp.le
  have A0:0≤a := by norm_num [a,T,xh]
  have aa:a≤δ := by
    have xd:=div_le_div_of_nonneg_left (by norm_num [T] : 0≤T) xp xhi
    dsimp [a,δ];linarith
  have amax:x*k≤D := by
    dsimp [k,D]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xlo) (show 0≤x+xl-1/2 by dsimp [xl] at xlo ⊢;linarith)]
  have w0 v : 0≤W v := p.nonneg (fun b=>a0 b v)
  have w1 v : W v≤1 := (p.mono (fun b=>a1 b v)).trans_eq (p.const 1)
  have d0 v:0≤d v := q.nonneg (a0 v)
  have rc : 0<r := lt_of_lt_of_le (by norm_num [rl]) rlo
  have hi0 : 0≤hi := by norm_num [hi,xl,xh]
  have t1:t≤hi := by
    apply le_of_mul_le_mul_right (a:=1-x) _ yp
    rw [quota]
    have cert:hi*(1-xh)=1/2-xl := by norm_num [hi,xl,xh]
    exact (sub_le_sub_left xlo _).trans (cert ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left xhi 1) hi0)
  let low v:ℝ:=if d v≤t then 1 else 0
  have h (v:I) : a*(d v-t*low v) ≤ x*k*q.E (fun z=>A v z*W z) := by
    by_cases sm:d v≤t
    · simp only [low,if_pos sm,mul_one]
      exact (mul_nonpos_of_nonneg_of_nonpos A0 (sub_nonpos.mpr sm)).trans
        (mul_nonneg xk (q.nonneg fun z=>mul_nonneg (a0 v z) (w0 z)))
    · simp only [low,if_neg sm,mul_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_right aa (d0 v)).trans (site v (lt_of_not_ge sm))
  have C:=q.mono h
  simp only [Law.scale,Law.sub] at C
  have m:q.E d=r := density
  have endw:= (weighted_end q A sy W).1
  change q.E (fun v=>q.E (fun z=>A v z*W z))=q.E (fun v=>d v*W v) at endw
  rw [m,endw] at C
  have p0:0≤q.E low := q.nonneg fun v=>by dsimp [low];split <;> norm_num
  have bp:t*q.E low≤hi*pCap := mul_le_mul t1 pl p0 hi0
  have cross := (_root_.abs_le.mp ((one_site q d W w0 w1 r).trans dev)).2
  have cross':q.E (fun v=>d v*W v)≤r*L+epsCap := by linarith only [cross]
  have cro0:=q.nonneg (fun v=>mul_nonneg (d0 v) (w0 v))
  have b1:=mul_le_mul_of_nonneg_left (sub_le_sub_left bp r) A0
  have b2:=mul_le_mul_of_nonneg_right amax cro0
  have Dc:0<D := by norm_num [D,xl]
  have b3:=mul_le_mul_of_nonneg_left cross' Dc.le
  have b4:a*(r-hi*pCap)≤D*(r*L+epsCap) := b1.trans (C.trans (b2.trans b3))
  have goal : (a/D)*(1-hi*pCap/rl)-epsCap/rl≤L := by
    have rl0:0<rl := by norm_num [rl]
    have a1':a/D*(1-hi*pCap/r)-epsCap/r≤L := by
      apply le_of_mul_le_mul_left (a:=D*r) _ (mul_pos Dc rc)
      have clear (v e:ℝ) : D*r*(a/D*(1-v/r)-e/r)=a*(r-v)-D*e := by field_simp [Dc.ne',rc.ne'];ring
      rw [clear];nlinarith only [b4]
    have fh:=div_le_div_of_nonneg_left (mul_nonneg hi0 (by norm_num [pCap] : 0≤pCap)) rl0 rlo
    have eh:=div_le_div_of_nonneg_left (by norm_num [epsCap] : 0≤epsCap) rl0 rlo
    linarith only [a1',mul_le_mul_of_nonneg_left (sub_le_sub_left fh 1) (div_nonneg A0 Dc.le),eh]
  exact goal
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.anchored_integral

