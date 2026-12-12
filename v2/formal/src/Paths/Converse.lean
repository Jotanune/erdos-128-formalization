import Paths.IntegralCases

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical

namespace Classes
variable {K} (c : Classes K)
theorem degree_move {i : ι} (hi : 0<K.w i) : K.d i=K.d (c.label i) := by
  apply K.supported_eq
  intro j hj
  rw [c.agree _ _ hi hj,←c.W_label (c.pos _ (c.mem _ hi)) hj]

theorem p_move {i j : ι} (hi : 0<K.w i) (hj : 0<K.w j) :
    K.p i j=K.p (c.label i) (c.label j) := by
  apply K.supported_eq
  intro k hk
  dsimp only
  rw [c.agree _ _ hi hk,c.agree _ _ hj hk,←c.W_label (c.pos _ (c.mem _ hi)) hk,
    ←c.W_label (c.pos _ (c.mem _ hj)) hk]

theorem replicate {n k μ : ℕ} (hc : c.Uniform n k μ) :
    K.r=k/(n:ℝ) ∧ Regular K ∧ K.u=K.r^2/n+(μ/(n:ℝ))^2*(1-K.r-1/n) := by
  obtain ⟨_,hs,hd,hp⟩:=hc
  have he (i : ι) (hi : 0<K.w i) : K.d i=k/(n:ℝ) := by
    rw [c.degree_move hi,c.degree hs (c.mem _ hi),hd _ (c.mem _ hi),←mul_div_assoc,mul_one]
  have hr : K.r=k/(n:ℝ) := (K.supported_eq (h:=fun _=>k/(n:ℝ)) he).trans (K.av_const _)
  have hg : Regular K:=fun i hi=>(he i hi).trans hr.symm
  have hg' (i : ι) (hi : i∈c.U) : K.p i i = K.r := by
    rw [←hg i (c.pos i hi)]
    apply K.supported_eq
    intro j hj
    dsimp only
    rw [c.W_label (c.pos i hi) hj]
    rcases c.two _ hi _ (c.mem _ hj) with h|h <;> rw [h] <;> ring
  refine ⟨hr,hg,?_⟩
  let m := (μ/(n:ℝ))^2
  let value := K.r^2/n+m*(1-K.r-1/n)
  refine Eq.trans (K.supported_eq (h:=fun _=>value) ?_) (K.av_const value)
  intro i hi
  dsimp only
  let s := fun j=>if c.label j=c.label i then (1:ℝ) else 0
  have hc : K.av (fun j=>K.p i j^2)=K.av (fun j=>K.r^2*s j+m*(1-K.W i j-s j)) := by
    apply K.supported_eq
    intro j hj
    dsimp only [s]
    rw [c.p_move hi hj,c.agree i j hi hj]
    by_cases h : c.label j=c.label i
    · rw [if_pos h,h,hg' _ (c.mem _ hi),no_loop]
      ring
    rw [if_neg h]
    rcases c.two _ (c.mem _ hi) _ (c.mem _ hj) with e|e
    · rw [c.common_count hs (c.mem _ hi) (c.mem _ hj),
        hp _ (c.mem _ hi) _ (c.mem _ hj) (Ne.symm h) e,e]
      unfold m
      ring
    · have h₀ := K.p_edge (c.label i) (c.label j)
      rw [e,one_mul] at h₀
      rw [h₀,e]
      ring
  have h₀ : K.av s=1/(n:ℝ) := hs _ (c.mem _ hi)
  have h₁ : K.av (K.W i)=K.r:=hg i hi
  rw [hc,K.av_add,K.av_mul,K.av_mul,K.av_sub,K.av_sub,K.av_const,h₀,h₁]
  unfold value
  ring
end Classes

theorem replicated {n k μ : ℕ} (h : BlowUp K n k μ) :
    K.r=k/(n:ℝ) ∧ Regular K ∧ K.u=K.r^2/n+(μ/(n:ℝ))^2*(1-K.r-1/n) := by
  obtain ⟨c,hc⟩ := h
  exact c.replicate hc

theorem converse {t : ℝ} (h : Band K.r t) (hx : Examples K) : SharpCycle K t := by
  unfold SharpCycle
  rcases hx with h₅|h₁₆|h₁₀₀
  · obtain ⟨hr,_,hu⟩:=replicated K h₅
    have hh:=h.at_r
    rw [alpha_val,beta_val,hr] at hh
    norm_num [Paths.A,Paths.Bden] at hh
    have hf : t^2+t=1 := by
      apply mul_left_cancel₀ (show 2*t+5≠0 by linarith only [h.pos])
      linarith only [hh]
    have hs : rate t=1/2 := by
      unfold rate
      rw [div_eq_iff h.apos.ne',alpha_val]
      simp only [σ,eval_X,num1,eval_plus,Paths.A]
      linarith only [hf]
    rw [hu,h.curve_relation,hs,hr]
    norm_num
  · obtain ⟨hr,_,hu⟩:=replicated K h₁₆
    have he : Band K.r 1 :=
      ⟨h.lower,h.upper,by norm_num,by norm_num,by rw [hr,alpha_val,beta_val];norm_num [Paths.A,Paths.Bden]⟩
    rw [hu,parameter_unique h he,hr]
    norm_num [curve,Paths.A,Paths.Bden]
  · obtain ⟨hr,_,hu⟩:=replicated K h₁₀₀
    have he : Band K.r 2 :=
      ⟨h.lower,h.upper,by norm_num,by norm_num,by rw [hr,alpha_val,beta_val];norm_num [Paths.A,Paths.Bden]⟩
    rw [hu,parameter_unique h he,hr]
    norm_num [curve,Paths.A,Paths.Bden]

theorem equality {t : ℝ} (h : Band K.r t) :
    (SharpPath K t ↔ Examples K) ∧ (SharpCycle K t ↔ Examples K) := by
  have he : SharpCycle K t ↔ Examples K := ⟨fun hz=>classification K ⟨h,hz⟩,converse K h⟩
  exact ⟨(equivalence K h).trans he,he⟩

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Classes.replicate
#print axioms L128.Paths.Plan.converse
#print axioms L128.Paths.Plan.equality
