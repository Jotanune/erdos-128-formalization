import CheapArithmetic
import Main_SmallCutScalar
open SparseHalfSuite.Cuts
namespace CheapCutTwoRoots
theorem geometry {x j i μ σ q  :  ℝ} (lower : 1/3 ≤ x) (upper : x<1/2) (ic : i ≤ 1/25)
    (keep : j + T ≤ i + cutEnvelope x) (prop : 4*T*(1-x)^2 ≤ j)
    (mass : (1-x)^2*μ=j)
    (sqid : σ*((1-x)^2*(1/2-x))=x*j-T*(1-x)) (sn : 0 ≤ σ)
    (quota : q*(1-x)=1/2-x)  : 
    xl ≤ x ∧ x ≤ xh ∧ rl ≤ 2*μ ∧ 2*μ ≤ rh ∧ q ≤ 2*μ ∧ σ ≤ 28/1000000000 ∧ minCut ≤ i ∧
    T/x-1/25 ≤ T-(i-j)  := by
  have xp : 0<x  := by linarith
  have yp : 0<1-x  := by linarith
  have kp : 0<1/2-x  := by linarith
  have mul0 :=mul_nonneg sn (mul_nonneg (sq_nonneg (1-x)) kp.le)
  rw [sqid] at mul0
  have rj : T*(1-x) ≤ x*j  := by linarith
  have pay :=mul_le_mul_of_nonneg_left keep xp.le
  have icx :=mul_le_mul_of_nonneg_left ic xp.le
  have c : T ≤ x*(1/25 + cutEnvelope x)  := by dsimp [T] at rj pay ⊢; nlinarith only [rj,pay,icx]
  have late : ¬x ≤ 3/8  := by
    intro mid
    rw [cutEnvelope,if_pos mid,SparseHalfSuite.Completion.lowerEnvelope] at c
    have slack :=mul_nonneg (mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr mid))
      (show 0 ≤ 3/2*(x + 1/3 + 3/8)-5/4 by linarith)
    dsimp [T] at c
    nlinarith only [slack,c,mid]
  rw [cutEnvelope,if_neg late] at keep c
  have cr :=cube_identity x
  have bnd  :  (x-2/5)^2*(27/80) ≤ 1/1000000000  := by
    have mult :=mul_nonneg (sq_nonneg (x-2/5)) (show 0 ≤ x/2 + 3/20-27/80 by linarith)
    dsimp [T] at c
    nlinarith only [cr,mult,c]
  have enl :=enclosure
  have xl0 : xl ≤ x  := by
    by_contra! h
    have sq :=mul_pos (sub_pos.mpr h) (show 0<4/5-xl-x by dsimp [xl] at *;linarith)
    nlinarith only [bnd,enl.1,sq]
  have xh0 : x ≤ xh  := by
    by_contra! h
    have sq :=mul_pos (sub_pos.mpr h) (show 0<xh + x-4/5 by dsimp [xh] at *;linarith)
    nlinarith only [bnd,enl.2.1,sq]
  have mu : 4*T ≤ μ  := by
    apply le_of_mul_le_mul_left (a :=(1-x)^2) _ (sq_pos_of_pos yp)
    nlinarith only [prop,mass]
  have rlo : rl ≤ 2*μ  := by dsimp [T,rl] at *;linarith only [mu]
  have psi : x*(1/2-x) ≤ xl*(1/2-xl)  := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr xl0) (show 0 ≤ x + xl-1/2 by dsimp [xl] at xl0 ⊢;linarith)]
  have jf : j ≤ 1/25 + xl*(1/2-xl)/2-T  := by nlinarith only [ic,keep,psi]
  have y2 : (1-xh)^2 ≤ (1-x)^2  := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr xh0) (show 0 ≤ 2-x-xh by dsimp [xh];linarith)]
  have rho : 2*μ ≤ rh  := by
    apply le_of_mul_le_mul_left (a :=(1-x)^2) _ (sq_pos_of_pos yp)
    have cap : 2*(1/25 + xl*(1/2-xl)/2-T) ≤ (1-xh)^2*rh  := by norm_num [xl,xh,T,rh]

    have hmul:=mul_le_mul_of_nonneg_right y2 (by norm_num [rh] : 0≤rh)
    dsimp [rh,xh,xl,T] at hmul jf cap ⊢
    nlinarith only [mass,jf,cap,hmul]
  have qcap : q ≤ rl  := by
    apply le_of_mul_le_mul_right (a :=1-x) _ yp
    have price : 1/2-xl ≤ rl*(1-xh)  := by norm_num [xl,xh,rl]
    have hmul:=mul_le_mul_of_nonneg_left (sub_le_sub_left xh0 1) (by norm_num [rl] : 0≤rl)
    dsimp [rl,xl,xh] at price hmul xl0 ⊢
    nlinarith only [quota,xl0,price,hmul]
  have ds :  x*j-T*(1-x) ≤ 1/1000000000  := by
    have max :=small_cut_price lower
    rw [cutEnvelope,if_neg late] at max pay
    dsimp [T] at *
    nlinarith only [pay,icx,max]
  have sb  :  σ ≤ 28/1000000000  := by
    apply le_of_mul_le_mul_right (a :=(1-x)^2*(1/2-x)) _ (mul_pos (sq_pos_of_pos yp) kp)
    rw [sqid]
    have prod :=mul_le_mul y2 (sub_le_sub_left xh0 (1/2)) (by norm_num [xh] : 0 ≤ 1/2-xh) (sq_nonneg (1-x))
    nlinarith only [ds,enl.2.2.1,mul_le_mul_of_nonneg_left prod (by norm_num  :  (0 : ℝ) ≤ 28/1000000000)]
  have imin : minCut ≤ i  := by
    have base : T ≤ x*(i + x*(1/2-x)/2)  := by dsimp [T] at keep rj ⊢; nlinarith only [rj,mul_le_mul_of_nonneg_left keep xp.le]
    have idiv : T/x ≤ i + x*(1/2-x)/2  := (div_le_iff₀ xp).mpr (by nlinarith only [base])
    have tx : T/xh ≤ T/x  := div_le_div_of_nonneg_left (by norm_num [T]) xp xh0
    dsimp [minCut]
    linarith only [idiv,tx,psi]
  have an : T/x-1/25 ≤ T-(i-j)  := by
    have tj : T/x ≤ T + j  := (div_le_iff₀ xp).mpr (by nlinarith only [rj])
    linarith
  exact ⟨xl0,xh0,rlo,rho,qcap.trans rlo,sb,imin,an⟩
end CheapCutTwoRoots
#print axioms CheapCutTwoRoots.geometry




