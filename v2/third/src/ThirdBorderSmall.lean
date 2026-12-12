import ThirdBorderDegrees
import Rigidity_VegaPublished
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Border
open Vega
noncomputable section
variable {K : Type} [Fintype K] {A : M K} {zone : K→Fin 3}
variable {u : V K} {P Q : V (Fin 3)}
variable {a b c d x y s m r : ℝ}


theorem scale_core (hand : coreHand A u) (pm : 0<m) (fit : 2*m≤∑ k,u k) :
    ∃ f : V K,(∀ k,0≤f k ∧ f k≤u k) ∧ (∑ k,f k)=m ∧ energy A f≤2*m^2/25 := by
  classical
  obtain ⟨f,box,mass,cost⟩:=hand
  let t:=2*m/(∑ k,u k)
  have size : 0<∑ k,u k:=by linarith only [pm,fit]
  have pos : 0≤t:=div_nonneg (by positivity) size.le
  have cap : t≤1:=(div_le_one size).mpr fit
  have tm : t*(∑ k,u k)=2*m:=div_mul_cancel₀ _ size.ne'
  refine ⟨fun k=>t*f k,fun k=>⟨mul_nonneg pos (box k).1,
    (mul_le_of_le_one_left (box k).1 cap).trans (box k).2⟩,?_,?_⟩
  · rw [←mul_sum,mass,←mul_div_assoc,tm]
    ring
  · change R4Rounding.cost A (fun k=>t*f k)≤_
    rw [R4Rounding.costScale]
    change t^2*energy A f ≤ _
    have eq := congrArg (fun z : ℝ=>z^2) tm
    dsimp only at eq
    linarith only [eq,mul_le_mul_of_nonneg_left cost (sq_nonneg t)]

theorem side_pick (unc : ∀ i,0≤u i) (hand : coreHand A u)
    (pn : ∀ i,0<P i) (yn : 0≤y)
    (room : 2*(1/2-side P y)≤∑ k,u k)
    (cap : ∀ i,P i≤5/48+side P y-1/3) (zone : K→Fin 3) :
    ∃ (f : V K) (R : V (Fin 3)) (b : ℝ),
      (∀ k,0≤f k ∧ f k≤u k) ∧ (∀ i,0≤R i ∧ R i≤P i) ∧ (0≤b ∧ b≤y) ∧
      (∑ k,f k)+(∑ i,R i)+b=1/2 ∧
      energy A f+(∑ i,zonal zone f i*R i)<1/50 := by
  rcases le_or_gt (1/2) (side P y) with full|small
  · let t:=(1/2)/side P y
    have size : 0<side P y:=by linarith only [full]
    have pos : 0≤t:=div_nonneg (by norm_num) size.le
    have hi : t≤1:=(div_le_one size).mpr full
    have eq : t*side P y=1/2:=div_mul_cancel₀ _ size.ne'
    refine ⟨0,fun i=>t*P i,t*y,fun i=>⟨le_rfl,unc i⟩,
      fun i=>⟨mul_nonneg pos (pn i).le,mul_le_of_le_one_left (pn i).le hi⟩,
      ⟨mul_nonneg pos yn,mul_le_of_le_one_left yn hi⟩,?_,?_⟩
    · simpa only [Pi.zero_apply,sum_const_zero,zero_add,←mul_sum,←mul_add,side] using eq
    · simp [R4Rounding.cost,form,zonal]
  · let m:=1/2-side P y
    have pm : 0<m:=sub_pos.mpr small
    obtain ⟨f,box,mass,cost⟩:=scale_core hand pm room
    refine ⟨f,P,y,box,fun i=>⟨(pn i).le,le_rfl⟩,⟨yn,le_rfl⟩,?_,?_⟩
    · rw [mass]
      dsimp [m,side]
      ring
    · rw [zone_integral]
      have bill := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (cap (zone i)) (box i).1)
      rw [←sum_mul,mass] at bill
      have eq : side P y=1/2-m:=by dsimp [m];ring
      rw [eq] at bill
      linarith only [bill,cost,sq_nonneg (m-325/2208)]

namespace Setup
variable (h : Setup A zone u P Q x y)
include h
theorem tiny (hand : coreHand A u) (small : ∀ i,zonal zone u i≤5/48) :
    beta (matrix A zone) (profile u P Q x y)<1/50 := by
  rcases le_total (side Q x) (side P y) with l|r
  · have cap (i) : P i ≤ 5/48+side P y-1/3 := by
      have f:=(h.nonneg i).2
      unfold excess at f
      linarith only [f,small i]
    obtain ⟨f,R,b,core,pos,cb,quota,cost⟩:=side_pick h.unc hand h.left h.und
      (by linarith only [l,h.total]) cap zone
    have half:=profile_half (P:=P) (Q:=Q) (x:=x) (y:=y) (a:=0) (R:=0)
      core pos (fun i=>⟨le_rfl,(h.right i).le⟩) ⟨le_rfl,h.first.le⟩ cb (by
        simpa only [Pi.zero_apply,sum_const_zero,add_zero] using quota)
    apply (beta_le h.law half).trans_lt
    rw [profile_energy]
    simpa only [Pi.zero_apply,sum_const_zero,add_zero,mul_zero,zero_mul,sub_zero] using cost
  · have cap (i) : Q i ≤ 5/48+side Q x-1/3 := by
      have f:=(h.nonneg i).1
      unfold excess at f
      linarith only [f,small i]
    obtain ⟨f,R,b,core,pos,cb,quota,cost⟩:=side_pick h.unc hand h.right h.first.le
      (by linarith only [r,h.total]) cap zone
    have half:=profile_half (P:=P) (Q:=Q) (x:=x) (y:=y) (b:=0) (L:=0)
      core (fun i=>⟨le_rfl,(h.left i).le⟩) pos cb ⟨le_rfl,h.und⟩ (by
        simpa only [Pi.zero_apply,sum_const_zero,add_zero] using quota)
    apply (beta_le h.law half).trans_lt
    rw [profile_energy]
    simpa only [Pi.zero_apply,sum_const_zero,add_zero,zero_add,mul_zero,zero_mul,sub_zero] using cost

theorem small_centres (hand : coreHand A u) (small : x+y≤1/18) :
    beta (matrix A zone) (profile u P Q x y)<1/50 := by
  by_cases light : ∀ i,zonal zone u i≤5/48
  · exact h.tiny hand light
  push_neg at light
  obtain ⟨t,large⟩:=light
  have triple : ∀ i:Fin 3,∃ j k, Choice i j k := by
    intro i
    fin_cases i
    · exact ⟨1,2,⟨by decide,by decide,by decide⟩⟩
    · exact ⟨0,2,⟨by decide,by decide,by decide⟩⟩
    · exact ⟨0,1,⟨by decide,by decide,by decide⟩⟩
  obtain ⟨j,k,c⟩:=triple t
  have sum:=h.slack_sum
  rw [three_sum c] at sum
  exact h.extend c (Or.inr ⟨large.le,by linarith only [h.sl t,sum,small]⟩)

theorem published_small_centres [DecidableEq K] (published : OrdinaryCore A) (small : x+y≤1/18) :
    beta (matrix A zone) (profile u P Q x y)<1/50 :=
  h.small_centres (normalized_core_hand A u h.unc (published_core_transfer A h.sy h.entries published)) small
end Setup

end
end SparseHalfSuite.Graphon.Third.Border
#print axioms SparseHalfSuite.Graphon.Third.Border.scale_core
#print axioms SparseHalfSuite.Graphon.Third.Border.side_pick
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.tiny
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.small_centres
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.published_small_centres
