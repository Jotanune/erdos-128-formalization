import RootGeometry
import CheapPhysicalMoment
namespace CheapDiscount
open SparseHalfSuite.Cuts CheapCutTwoRoots
noncomputable abbrev tPrice : ℝ := 2397/100000

theorem geometry_fraction {x j i σ : ℝ} (lower:1/3≤x) (upper:x<1/2) (ic:i≤1/25)
    (keep:j+tPrice ≤  i+cutEnvelope x) (ident:σ*((1-x)^2*(1/2-x))=x*j-tPrice*(1-x))
    (sn:0≤σ) :
    let k:=1/2-x
    let loss:=1/25+x*k/2-tPrice-j
    let φ:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    39/100≤x ∧ x≤41/100 ∧ 0≤φ ∧ 0≤loss ∧ 1/25-loss≤ i ∧
      ∃ f:ℝ,0≤f ∧ f≤1 ∧ loss*x=f*φ ∧ σ*((1-x)^2*k)=(1-f)*φ := by
  intro k loss φ
  have xp:0<x := by linarith
  have kp:0<1/2-x:=by linarith
  have zero:=mul_nonneg sn (mul_nonneg (sq_nonneg (1-x)) kp.le)
  rw [ident] at zero
  have pay:=mul_le_mul_of_nonneg_left keep xp.le
  have ix:=mul_le_mul_of_nonneg_left ic xp.le
  have c:tPrice ≤ x*(1/25+cutEnvelope x) := by dsimp [tPrice] at *;nlinarith only [zero,pay,ix]
  have mid:¬x≤3/8 := by
    intro m
    rw [cutEnvelope,if_pos m,SparseHalfSuite.Completion.lowerEnvelope] at c
    have slack:=mul_nonneg (mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr m))
      (show 0≤3/2*(x+1/3+3/8)-5/4 by linarith)
    dsimp [tPrice] at c;nlinarith only [slack,c,m]
  rw [cutEnvelope,if_neg mid] at c keep
  have φ0:0≤φ := by dsimp [φ,tPrice] at *;nlinarith only [c,cube_identity x]
  have sqb:(x-2/5)^2*(27/80)≤3/100000 := by
    have z:=mul_nonneg (sq_nonneg (x-2/5)) (show 0≤x/2+3/20-27/80 by linarith)
    dsimp [φ,tPrice] at φ0;nlinarith only [φ0,z]
  have xl:39/100≤x := by
    by_contra! h
    nlinarith only [sqb,mul_pos (sub_pos.mpr h) (show 0<4/5-39/100-x by linarith)]
  have xh:x≤41/100 := by
    by_contra! h
    nlinarith only [sqb,mul_pos (sub_pos.mpr h) (show 0<x+41/100-4/5 by linarith)]
  have l0:0≤loss := by dsimp [loss,k,cutEnvelope] at *;linarith only [keep,ic]
  have i0:1/25-loss≤ i := by dsimp [loss,k];linarith only [keep]
  have diff:σ*((1-x)^2*k)=φ-loss*x := by rw [show k=1/2-x from rfl,ident];dsimp [φ,loss,k];ring
  have lx:loss*x≤φ := by have z:=mul_nonneg sn (mul_nonneg (sq_nonneg (1-x)) kp.le);rw [←show k=1/2-x from rfl,diff] at z;linarith
  refine ⟨xl,xh,φ0,l0,i0,?_⟩
  rcases eq_or_lt_of_le φ0 with z|pos
  · have lz:loss*x=0:=le_antisymm (z.symm ▸ lx) (mul_nonneg l0 xp.le)
    exact ⟨0,by norm_num,by norm_num,by rw [lz,zero_mul],by rw [diff,lz,←z];ring⟩
  · refine ⟨loss*x/φ,div_nonneg (mul_nonneg l0 xp.le) pos.le,(div_le_one pos).mpr lx,?_,?_⟩
    · field_simp
    · rw [diff];field_simp

end CheapDiscount
#print axioms CheapDiscount.geometry_fraction



