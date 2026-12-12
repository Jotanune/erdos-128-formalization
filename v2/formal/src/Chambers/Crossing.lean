import Chambers.Measure

/-! Three ways of filling the prescribed mass, with a proof for zero
reserve as well. The two selected laws invoke only the explicitly typed
partition input. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Universal Universal.Fill Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
universe u

def target : ℝ := 23/1000

structure Crossing (s : State) : Prop where
  hit : 2*target ≤ s.p+2*s.x*s.j+s.x^2*s.k
  add : 2*target ≤ s.p+2*s.x*s.j+(16/27)*s.x*s.h^2
  drop : 2*target ≤ s.p+2*s.x*s.j+(2*s.x-1)*s.k+(16/27)*(1-s.x)*(s.m-s.h)^2

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
  {R : Stack V} {x : ℝ}

theorem Stack.Valid.half (h : R.Valid G w) (hx : 0 ≤ x) (hu : x ≤ 1) (hm : x*R.m = R.h) :
    PhysicalHalf w (fun v => R.P v + x*R.U v) := by
  refine ⟨fun v => ⟨add_nonneg (h.pn v) (mul_nonneg hx (h.un v)),?_⟩,?_⟩
  · exact (add_le_add_left (mul_le_of_le_one_left (h.un v) hu) _).trans (h.capacity v)
  · rw [sum_add_distrib,← mul_sum,← Stack.m,hm,Stack.h]
    ring

theorem Stack.Valid.hit (h : R.Valid G w) (ce : NoCheapHalf G w target)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hm : x*R.m = R.h) :
    2*target ≤ R.p G+2*x*R.j G+x^2*R.k G := by
  have H := ce _ (h.half hx hu hm)
  rw [energy_affine] at H
  unfold Stack.p Stack.j Stack.k
  linarith only [H]

theorem Stack.Valid.add (h : R.Valid G w) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (ce : NoCheapHalf G w target)
    (ha : 0 ≤ R.h) (hb : R.h ≤ R.m) (hh : 0 < R.m) (hm : x*R.m=R.h) :
    2*target ≤ R.p G+2*x*R.j G+(16/27)*x*R.h^2 := by
  obtain ⟨F,hF,hcost⟩ := Selection.linear_selection bcl tf h.un
    (show ∑ v,R.U v=R.m from rfl) hh ha hb (weightedDegree G R.P)
  rw [← interaction_eq_degree_sum,← interaction_eq_degree_sum] at hcost
  have hf : PhysicalHalf w (fun v => R.P v + F v) := by
    refine ⟨fun v => ⟨add_nonneg (h.pn v) (hF.1 v).1,?_⟩,?_⟩
    · exact (add_le_add_left (hF.1 v).2 _).trans (h.capacity v)
    · rw [sum_add_distrib,hF.2,Stack.h];ring
  have he := energy_affine G R.P F 1
  simp only [one_mul,one_pow] at he
  have hc := ce _ hf
  rw [he] at hc
  have hx : R.h/R.m=x := (div_eq_iff hh.ne').mpr hm.symm
  have hd : 8*R.h^3/(27*R.m) = (8/27)*x*R.h^2 := by
    rw [← hx]
    field_simp
    ring
  rw [hx,hd] at hcost
  unfold Stack.p Stack.j
  linarith only [hc,hcost]

theorem Stack.Valid.drop (h : R.Valid G w) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (ce : NoCheapHalf G w target)
    (ha : 0 ≤ R.h) (hb : R.h ≤ R.m) (hh : 0 < R.m) (hm : x*R.m=R.h) :
    2*target ≤ R.p G+2*x*R.j G+(2*x-1)*R.k G+(16/27)*(1-x)*(R.m-R.h)^2 := by
  let D := fun v => R.P v+R.U v
  obtain ⟨F,hF,hcost⟩ := Selection.linear_selection bcl tf h.un
    (show ∑ v,R.U v=R.m from rfl) hh (sub_nonneg.mpr hb) (sub_le_self _ ha)
    (fun v => -weightedDegree G D v)
  simp only [mul_neg,sum_neg_distrib,← interaction_eq_degree_sum] at hcost
  have hf : PhysicalHalf w (fun v => D v-F v) := by
    refine ⟨fun v => ⟨sub_nonneg.mpr ?_,?_⟩,?_⟩
    · exact (hF.1 v).2.trans (le_add_of_nonneg_left (h.pn v))
    · exact (sub_le_self _ (hF.1 v).1).trans (h.capacity v)
    · unfold D
      rw [sum_sub_distrib,sum_add_distrib,hF.2,Stack.h,Stack.m];ring
  have he : energy G D = energy G R.P+interaction G R.P R.U+energy G R.U := by
    simpa only [one_mul,one_pow] using energy_affine G R.P R.U 1
  have hi : interaction G D R.U = interaction G R.P R.U+2*energy G R.U := by
    rw [interaction_symm]
    have hi := interaction_shift G R.U R.P R.U 1
    rw [interaction_self,interaction_symm G R.U R.P] at hi
    simpa only [one_mul] using hi
  have hc := ce _ hf
  rw [energy_sub,he] at hc
  have hx : (R.m-R.h)/R.m=1-x := (div_eq_iff hh.ne').mpr (by linarith only [hm])
  have hd : 8*(R.m-R.h)^3/(27*R.m) = (8/27)*(1-x)*(R.m-R.h)^2 := by
    rw [← hx]
    field_simp
    ring
  rw [hx,hd,hi] at hcost
  unfold Stack.p Stack.j Stack.k
  linarith only [hc,hcost]

theorem Stack.Valid.cross (h : R.Valid G w) (bcl : Selection.Partitions.{u})
    (tf : TriangleFree G) (ce : NoCheapHalf G w target) (t : ℝ)
    (ha : 0 ≤ R.h) (hb : R.h ≤ R.m)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hm : x*R.m=R.h) : Crossing (R.state G t x) := by
  have hit := h.hit ce hx hu hm
  rcases (ha.trans hb).eq_or_lt with hz | hp
  · have he := nonnegative_mass_zero h.un hz.symm
    have Hk : R.k G = 0 := by
      unfold Stack.k
      rw [show R.U=fun _ => 0 from funext he]
      simp [energy]
    have Hh : R.h = 0 := by linarith only [ha,hb,hz]
    refine ⟨hit,?_,?_⟩ <;> simpa [Stack.state,Hh,← hz,Hk] using hit
  · exact ⟨hit,h.add bcl tf ce ha hb hp hm,h.drop bcl tf ce ha hb hp hm⟩

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.Stack.Valid.cross
