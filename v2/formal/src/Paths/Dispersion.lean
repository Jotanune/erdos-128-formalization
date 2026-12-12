import Paths.Regular

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)


theorem supported_edge {f g : ι → ι → ι → ℝ}
    (h : ∀ i j k,0<K.w i → 0<K.w j → 0<K.w k → f i j k=g i j k) : K.edge f=K.edge g := by
  apply K.supported_eq
  intro i hi
  apply K.supported_eq
  intro j hj
  apply K.supported_eq
  intro k hk
  dsimp only
  rw [h i j k hi hj hk]

def variance (c : ℝ) :=
  K.gap (fun i j=>(K.r-K.p i j)*(K.p i j-c)^2)

theorem variance_eq (hr : Regular K) (c : ℝ) :
    variance K c=K.edge (fun i j _=>(K.p i j-c)^2) := by
  rw [K.edge_reduce (fun i j=>(K.p i j-c)^2),←K.pair_sub,←K.pair_sub]
  apply K.supported_eq
  intro i _
  apply K.supported_eq
  intro j hj
  dsimp only
  rw [hr j hj]
  linear_combination (K.p i j-c)^2*K.p_edge i j

theorem variance_split (hr : Regular K) (c : ℝ) :
    variance K c=K.edge (fun i j k=>(K.P i j k-c)^2)+
      1/4*K.edge (fun i j k=>(K.p i j-K.p i k)^2) := by
  have he := K.flip_edge (fun i j _=>(K.p i j-c)^2)
  rw [variance_eq K hr]
  calc
    _ = 1/2*(K.edge (fun i j _=>(K.p i j-c)^2)+K.edge (fun i _ k=>(K.p i k-c)^2)) :=
       by linarith only [he]
    _ = _ := by
      rw [←K.edge_add,←K.edge_mul,←K.edge_mul,←K.edge_add]
      apply K.same_edge
      intro i j k
      dsimp only [Kernel.P]
      ring

theorem reg_phi_aux {t : ℝ} (b : Bool) (h : Band K.r t) :
    val t (setup b).p0+val t (setup b).p1*K.r+val t (setup b).p2*K.r =
      -(val t q*val t α*val t β)*(K.r*rate t) := by
  simp only [setup,eval_mul,eval_sub,eval_neg]
  have ha:=h.apos
  unfold rate
  field_simp
  ring_nf
  all_goals rw [h.at_r]
  all_goals ring

theorem reg_phi {t : ℝ} (b : Bool) (h : Band K.r t) (hr : Regular K) :
    eSym K (setup b) t = val t q^2*val t α^4*val t β^2*
      K.edge (fun i j k=>(K.P i j k-K.r*rate t)^2) := by
  unfold eSym
  rw [K.phi_eq,←K.edge_mul,←K.edge_mul]
  apply supported_edge
  intro i j k hi hj hk
  dsimp only [Kernel.D]
  rw [hr i hi,hr j hj,hr k hk,show (K.r+K.r)/2=K.r by ring,reg_phi_aux K b h]
  simp only [setup,eval_pow,eval_mul]
  ring

theorem reg_psi (b : Bool) (t : ℝ) (hr : Regular K) :
    eAnti K (setup b) t = (val t q-12*val t π)*val t α^4*val t q*val t β^2/4*
      K.edge (fun i j k=>(K.p i j-K.p i k)^2) := by
  unfold eAnti
  rw [K.psi_eq,←K.edge_mul,←K.edge_mul]
  apply supported_edge
  intro i j k _ hj hk
  dsimp only
  rw [hr j hj,hr k hk]
  norm_num [setup]

theorem dispersion {t : ℝ} (h : Band K.r t) (hr : Regular K) :
    variance K (K.r*rate t) ≤ val t scale/((val t q-12*val t π)*val t β)*
      (K.u-(K.r-curve t)*K.r^2) := by
  have hu : Use false t:=⟨h.lo,h.hi,by simp⟩
  have hh:=residual_control K h hu
  obtain ⟨hx,_,hz,hj,hv⟩:=regular_moments K hr
  rw [hx,hz,hj,hv,reg_phi K false h hr,reg_psi K false t hr] at hh
  have hh' := remainder_nn K h hu
  have hp := K.edge_nonneg (f:=fun i j k=>(K.P i j k-K.r*rate t)^2) (fun _ _ _=>sq_nonneg _)
  have he:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h.ppos.le
      (pow_nonneg h.apos.le 4)) h.qp.le) (sq_nonneg (val t β))) hp
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos h.qpos h.bpos),variance_split K hr]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (pow_pos h.apos 4) h.bpos) h.qp)
  unfold factor at hh
  linarith only [hh,hh',he]

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.variance_split
#print axioms L128.Paths.Plan.reg_phi
#print axioms L128.Paths.Plan.dispersion
