import PetersenStability.Concentration

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

theorem interaction_cap (G : SimpleGraph V) (u : ∀ i,0≤X i) (v : ∀ i,0≤Y i)
    (hu : ∑ i,X i=x) (hv : ∑ i,Y i=y) : interaction G X Y≤x*y := by
  rw [interaction_eq_degree_sum,←hv,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (degree_range G u hu i).2 (v i)

theorem restore (hw : Normalized w) (H : NoCheapHalf G w T) {f : V → ℝ}
    (hc : ∀ i,0≤f i ∧ f i≤w i) (hm : ∑ i,f i=x) :
    T ≤ energy G f+max (1/2-x) 0/2 := by
  have hn := fun i=>(hc i).1
  rcases le_total (1/2) x with p|p
  · have hp : 0<x := by linarith
    have h : PhysicalHalf w (fun i=>1/2/x*f i) := by
      refine ⟨fun i=>⟨mul_nonneg (by positivity) (hn i),
        (mul_le_of_le_one_left (hn i) ((div_le_one hp).mpr p)).trans (hc i).2⟩,?_⟩
      rw [←mul_sum,hm,div_mul_cancel₀ _ hp.ne']
    rw [max_eq_right (sub_nonpos.mpr p)]
    have he := energy_mono G (fun i=>(h.1 i).1)
      (fun i=>mul_le_of_le_one_left (hn i) ((div_le_one hp).mpr p))
    linarith only [he,H _ h]
  · let z i := w i-f i
    have u (i : V) : 0≤z i := sub_nonneg.mpr (hc i).2
    have m : ∑ i,z i=1-x := by unfold z;rw [sum_sub_distrib,hw.2,hm]
    have h := fill H hn u (fun i=>by unfold z;linarith) m (sub_nonneg.mpr p)
      (by linarith) (by linarith) (by rw [hm];ring)
    have a := interaction_cap G hn u hm m
    have b := energy_le_half_mass_sq G u
    rw [m] at b
    rw [max_eq_left (sub_nonneg.mpr p)]
    have w0 : 0<1-x := by linarith
    have u0 := sub_nonneg.mpr p
    have u1 : 0≤(1-x)^2*(1/2-x)^2 := by positivity
    apply (mul_le_mul_left (pow_pos w0 2)).mp
    linarith only [h,u1,mul_le_mul_of_nonneg_left a (mul_nonneg w0.le u0),
      mul_le_mul_of_nonneg_left b (sq_nonneg (1/2-x))]

theorem signed_restore (hw : Normalized w) (H : NoCheapHalf G w T)
    {F : V → ℝ} (h : ∀ i,-w i≤F i ∧ F i≤w i) :
    4*T≤energy G w+energy G F+|∑ i,F i|/2 := by
  have one (c : ℝ) (hc : c=1 ∨ c= -1) :
      T ≤ (1/2)^2*(energy G w+c*interaction G w F+c^2*energy G F)+
        max (1/2-1/2*(1+c*∑ i,F i)) 0/2 := by
    rw [←energy_affine,←energy_scale]
    apply restore hw H
    · intro i
      rcases hc with rfl|rfl <;> constructor <;> linarith only [(h i).1,(h i).2]
    rw [←mul_sum,sum_add_distrib,←mul_sum,hw.2]
  have a := one 1 (Or.inl rfl)
  have b := one (-1) (Or.inr rfl)
  rcases le_total (∑ i,F i) 0 with k|k
  · rw [max_eq_left (by linarith only [k])] at a
    rw [max_eq_right (by linarith only [k])] at b
    rw [abs_of_nonpos k]
    linarith only [a,b]
  rw [max_eq_right (by linarith only [k])] at a
  rw [max_eq_left (by linarith only [k])] at b
  rw [abs_of_nonneg k]
  linarith only [a,b]

end
end L128.PetersenStability
#print axioms L128.PetersenStability.restore
#print axioms L128.PetersenStability.signed_restore

