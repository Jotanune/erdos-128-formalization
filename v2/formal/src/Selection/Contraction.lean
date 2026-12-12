import Selection.Variance

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ} {μ : V → ℝ}

/-- The endpoint Young inequalities suffice here in place of a general
operator-norm inequality. No independence of adjacent degrees is assumed. -/
theorem young_pair (G : SimpleGraph V) (hn : ∀ v,0 ≤ μ v)
    (f q : V→ℝ) (hq : ∀ v,q v^2 ≤ f v^2) :
    0 ≤ interaction G μ (fun v=>μ v*f v^2)+
      interaction G (fun v=>μ v*f v) (fun v=>μ v*q v) := by
  unfold interaction
  rw [←add_div,←sum_add_distrib]
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro u _
  rw [←sum_add_distrib]
  apply sum_nonneg
  intro v _
  split_ifs
  · have hb : 0 ≤ f u^2+f v^2+f u*q v+q u*f v := by
      linarith only [sq_nonneg (f u+q v),sq_nonneg (f v+q u),hq u,hq v]
    linarith only [mul_nonneg (mul_nonneg (hn u) (hn v)) hb]
  · norm_num

theorem Small.contraction (h : Small G H k s) (q : V → ℝ)
    (hq : ∀ v,q v^2 ≤ delta G H s v^2) :
    -interaction G (eta G H s) (fun v=>unit H k v*q v) ≤ sig G H k s := by
  let f (v : V) := unit H k v*delta G H s v^2
  have he : k*interaction G (unit H k) f = interaction G H f := by
    simp only [←interaction_scale,interaction_symm G (unit H k) f,
      recover H h.hp,interaction_symm G f H]
  have hi : interaction G H f ≤ sig G H k s := by
    rw [interaction_eq_degree_sum]
    apply sum_le_sum
    intro v _
    exact mul_le_of_le_one_right (mul_nonneg (h.norm.1 v) (sq_nonneg _)) (h.hd v)
  have lh := young_pair G h.norm.1 (delta G H s) q hq
  change 0 ≤ interaction G (unit H k) f+
      interaction G (drift G H k s) (fun v=>unit H k v*q v) at lh
  rw [h.drift_scaled,interaction_symm,interaction_scale,interaction_symm]
  linarith only [he,hi,mul_nonneg h.hp.le lh]

theorem Small.self_bound (h : Small G H k s) :
    -selfCross G H k s ≤ sig G H k s := h.contraction _ (fun _=>le_rfl)

theorem Small.tilt_bound (h : Small G H k s) :
    -(k-1)*crossTilt G H k s ≤ sig G H k s := by
  let q (v : V) := (k-1)*corrector G H k s v
  have hq (v : V) : q v^2 ≤ delta G H s v^2 := by
    let x := weightedDegree G H v
    have hx : 0 ≤ x := (degree_range G h.hn h.hm v).1
    have hh : 0 ≤ (k-1)*x/(k-x) :=
      div_nonneg (mul_nonneg (by linarith only [h.hk]) hx) (h.pos v).le
    have hu : (k-1)*x/(k-x) ≤ 1 := by
      apply (div_le_one (h.pos v)).mpr
      unfold x
      linarith only [mul_le_mul_of_nonneg_left (h.hd v) h.hp.le]
    have hi : q v=((k-1)*x/(k-x))*delta G H s v := by
      unfold q x corrector
      ring
    rw [hi,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [hh,hu])
  have ht := h.contraction q hq
  have hi : (fun v=>unit H k v*q v) = fun v=>(k-1)*(unit H k v*corrector G H k s v) := by
    funext v
    unfold q
    ring
  rw [hi,interaction_scale] at ht
  unfold crossTilt
  linarith only [ht]

theorem Small.penalty_bound (h : Small G H k s) :
    sig G H k s ≤ k^2/(k-s)*penalty G H k s := by
  unfold sig penalty
  rw [←lawMean_smul]
  apply mean_mono h.norm.1
  intro v
  have hk := h.pos v
  have hs := h.margin
  have hu : (k-s)*(k-weightedDegree G H v) ≤ k^2 := by
    rw [sq]
    exact mul_le_mul (sub_le_self k h.range.1)
      (sub_le_self k (degree_range G h.hn h.hm v).1) hk.le h.hp.le
  rw [div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos hs hk)).mpr
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (delta G H s v))]

end
end L128.Selection
#print axioms L128.Selection.young_pair
#print axioms L128.Selection.Small.contraction
#print axioms L128.Selection.Small.self_bound
#print axioms L128.Selection.Small.tilt_bound
#print axioms L128.Selection.Small.penalty_bound
