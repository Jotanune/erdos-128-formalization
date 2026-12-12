import Selection.Cut

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {A B : V → ℝ} {a r z : ℝ}

theorem Split.missing_edges (h : Split G H A B a r) (tf : TriangleFree G) :
    a * energy G B ≤ r * (a*r-interaction G A B) := by
  let g (v : V) := B v*(a-weightedDegree G A v)
  have hlo : a*energy G B ≤ interaction G B g := by
    unfold energy interaction
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    split_ifs with he
    · have hp := adjacent_crossDegree_sum_le G tf A h.left Set.univ he
      simp only [crossDegree,setMass,Set.mem_univ,true_and,if_true,h.massA] at hp
      change weightedDegree G A u + weightedDegree G A v ≤ a at hp
      unfold g
      linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (h.right u) (h.right v))]
    · simp
  have hn (v : V) : 0 ≤ g v :=
    mul_nonneg (h.right v) (sub_nonneg.mpr (degree_range G h.left h.massA v).2)
  have hg : ∑ v,g v = a*r-interaction G A B := by
    simp only [g,mul_sub,sum_sub_distrib,←sum_mul,h.massB,interaction_eq_degree_sum,mul_comm r a]
  apply hlo.trans
  rw [interaction_eq_degree_sum,←hg,mul_comm r,sum_mul]
  exact sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
    (degree_range G h.right h.massB v).2 (hn v)

theorem big_cost {b e p : ℝ} (hz : 0 ≤ z) (hr : 0 < r) (hp : 0 ≤ p)
    (pa : p*a=z-r) (lo : 0 ≤ b) (hi : b ≤ r^2/4) (q : a*b ≤ r*(a*r-e)) :
    z*(b+p*e) ≤ 9*z^3/32 := by
  have hh : r*(b+p*e) ≤ (2*r-z)*b+r^2*(z-r) := by
    linarith only [mul_le_mul_of_nonneg_left q hp,
      congrArg (fun x => x*b) pa,congrArg (fun x => x*r^2) pa]
  have hb : b+p*e ≤ 9*z^2/32 := by
    apply le_of_mul_le_mul_left _ hr
    apply hh.trans
    rcases le_total z (2*r) with h|h
    · linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h),
        mul_nonneg hr.le (sq_nonneg (4*r-3*z))]
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) lo,
        mul_nonneg hr.le (sq_nonneg (2*r-z)),mul_nonneg hr.le (sq_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left hb hz]

theorem large_neighbourhood (tf : TriangleFree G) (h : Split G H A B a r)
    (hm : a+r=1) (hz : 1/2 ≤ z) (ha : z ≤ a) : Model G H z z (9*z^3/32) := by
  have ho : 0 < z := by linarith
  have hp := ho.trans_le ha
  have hu : z ≤ 1 := by linarith only [h.masses.2,hm,ha]
  have hzr : r ≤ z := by linarith only [hm,ha,hz]
  let p:= (z-r)/a
  have pa : p*a = z-r := div_mul_cancel₀ _ hp.ne'
  have pn : 0 ≤ p := div_nonneg (sub_nonneg.mpr hzr) hp.le
  have ps : p ≤ 1 := (div_le_one hp).mpr (by linarith only [hm,hu])
  have he := h.portion (div_nonneg ho.le hp.le) ((div_le_one hp).mpr ha)
    (y:=0) le_rfl (by norm_num) (c:=z) (by rw [div_mul_cancel₀ _ hp.ne']; ring)
  have hf := h.portion pn ps (y:=1) (by norm_num) le_rfl (c:=z) (by linarith)
  have heq (v : V) :
      (1-z)*(z/a*A v+0*B v)+z*(p*A v+1*B v)=z*H v := by
    rw [←h.join v]
    have hi : (1-z)*(z/a) + z*p = z := by
      apply mul_right_cancel₀ hp.ne'
      rw [add_mul,mul_assoc,mul_assoc z,pa,div_mul_cancel₀ _ hp.ne']
      linarith only [congrArg (fun x=>z*x) hm]
    linarith only [congrArg (fun x=>x*A v) hi]
  apply (mix_two G (1-z) z (sub_nonneg.mpr hu) ho.le (by ring) he hf heq).weaken
  rw [h.cost,h.cost]
  have hb := weighted_mantel G tf B h.right
  rw [h.massB] at hb
  have hn := energy_nonneg G h.right
  rcases h.masses.2.lt_or_eq with hr|hr
  · linarith only [big_cost ho.le hr pn pa hn hb (h.missing_edges tf)]
  · have hh : B = fun _=>0 := funext (nonnegative_mass_zero h.right (h.massB.trans hr.symm))
    have hg : interaction G A B=0 := by rw [hh,interaction_zero]
    have hzero : energy G B=0 := by rw [←hr] at hb;linarith
    rw [hg,hzero]
    simp
    positivity

end
end L128.Selection
#print axioms L128.Selection.Split.missing_edges
#print axioms L128.Selection.big_cost
#print axioms L128.Selection.large_neighbourhood
