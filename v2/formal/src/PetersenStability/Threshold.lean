import PetersenStability.Bias

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem slice_threshold (hx : ∀u,0≤X u) (f : V → ℝ) (t : ℝ)
    (lo : vol X {u| f u<t} ≤ h) (hi : h≤vol X {u | f u≤t}) :
    ∃A : V → ℝ, (∀u,0≤A u ∧ A u≤X u) ∧ (∑u,A u)=h ∧
      av A f=t*h-av X (fun u=>max (t-f u) 0) := by
  let L : Set V := {u|f u<t}
  let U : Set V := {u|f u≤t}
  have phi : ∃r:ℝ,0≤r ∧ r≤1 ∧ vol X L+r*(vol X U-vol X L)=h := by
    rcases (lo.trans hi).eq_or_lt with q|q
    · refine ⟨0,le_rfl,zero_le_one,?_⟩
      rw [zero_mul,add_zero]
      exact le_antisymm lo (hi.trans q.ge)
    have den : 0<vol X U-vol X L := sub_pos.mpr q
    refine ⟨(h-vol X L)/(vol X U-vol X L),div_nonneg (sub_nonneg.mpr lo) den.le,
      (div_le_one den).mpr (sub_le_sub hi le_rfl),?_⟩
    rw [div_mul_cancel₀ _ den.ne']
    ring
  obtain ⟨r,rn,ru,rm⟩:=phi
  let m u := ind L u+r*(ind U u-ind L u)
  have f0 (u : V) (q : f u<t) : m u=1 := by
    simp [m,L,U,ind,q,q.le]
  have f1 (u : V) (q : f u=t) : m u=r := by
    simp [m,L,U,ind,q]
  have f2 (u : V) (q : t<f u) : m u=0 := by
    simp [m,L,U,ind,q.not_gt,q.not_ge]
  let a u := X u*m u
  have E : (∑u,a u)=h := by
    change av X m=h
    unfold m
    rw [av_add,av_mul,av_sub]
    exact rm
  refine ⟨a,?_,E,?_⟩
  · intro u
    have H : 0≤m u ∧ m u≤1 := by
      rcases lt_trichotomy (f u) t with q|q|q
      · rw [f0 u q];norm_num
      · rw [f1 u q];exact ⟨rn,ru⟩
      rw [f2 u q];norm_num
    exact ⟨mul_nonneg (hx u) H.1,mul_le_of_le_one_right (hx u) H.2⟩
  rw [←E]
  unfold av
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  dsimp only [a]
  rcases lt_trichotomy (f u) t with q|q|q
  · rw [f0 u q,max_eq_left (sub_nonneg.mpr q.le)]
    ring
  · rw [f1 u q,q,sub_self,max_self];ring
  rw [f2 u q,max_eq_right (sub_nonpos.mpr q.le)]
  ring

def Four (t : ℝ) := t=0 ∨ t=1 ∨ t=2 ∨ t=3

theorem best_four (hx : ∀u,0≤X u) (hX : ∑u,X u=x) (hn : 0≤h) (hp : h≤x)
    (f : V → ℝ) (hf : ∀u,Four (f u)) :
    ∃A : V → ℝ, (∀u,0≤A u ∧ A u≤X u) ∧ (∑u,A u)=h ∧
      ∃t,Four t ∧ av A f=t*h-av X (fun u=>max (t-f u) 0) := by
  have point : ∃t,Four t ∧ vol X {u| f u<t}≤h ∧ h≤vol X {u| f u≤t} := by
    by_cases h0 : h≤vol X {u| f u≤0}
    · refine ⟨0,Or.inl rfl,?_,h0⟩
      have E : (ind {u| f u<0})=(fun _=>0) := by
        funext u
        apply ind_out
        change ¬ f u<0
        rcases hf u with q|q|q|q <;> linarith only [q]
      rw [vol,E,av_const hX,mul_zero]
      exact hn
    by_cases h1 : h≤vol X {u| f u≤1}
    · refine ⟨1,Or.inr (Or.inl rfl),?_,h1⟩
      refine le_trans (vol_mono hx ?_) (not_le.mp h0).le
      intro u hu
      change f u<1 at hu
      change f u≤0
      rcases hf u with q|q|q|q <;> linarith only [q,hu]
    by_cases h2 : h≤vol X {u| f u≤2}
    · refine ⟨2,Or.inr (Or.inr (Or.inl rfl)),?_,h2⟩
      refine le_trans (vol_mono hx ?_) (not_le.mp h1).le
      intro u hu
      change f u<2 at hu
      change f u≤1
      rcases hf u with q|q|q|q <;> linarith only [q,hu]
    refine ⟨3,Or.inr (Or.inr (Or.inr rfl)),?_,?_⟩
    · refine le_trans (vol_mono hx ?_) (not_le.mp h2).le
      intro u hu
      change f u<3 at hu
      change f u≤2
      rcases hf u with q|q|q|q <;> linarith only [q,hu]
    have E : ind {u| f u≤3}=(fun _=>1) := by
      funext u
      apply ind_in
      change f u≤3
      rcases hf u with q|q|q|q <;> linarith only [q]
    rw [vol,E,av_const hX,mul_one]
    exact hp
  obtain ⟨t,ht,lo,hi⟩:=point
  obtain ⟨a,ha,hm,q⟩:=slice_threshold hx f t lo hi
  exact ⟨a,ha,hm,t,ht,q⟩


end
end L128.PetersenStability
#print axioms L128.PetersenStability.slice_threshold
#print axioms L128.PetersenStability.best_four

