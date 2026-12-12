import Curve.Profiles
import Universal.Retention

namespace L128.Curve
open Erdos128 Universal Universal.Price
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w I : V → ℝ}

theorem independent_cap (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (hr : density G w ≤ 3197/10000) (hI : Subweight w I) (h0 : energy G I = 0) :
    (∑ i,I i) < 2/5 := by
  by_contra! h
  let c := (2/5) / (∑ i,I i)
  have hp : 0 < ∑ i,I i := by linarith
  have hc : 0 ≤ c := by unfold c;positivity
  have hc' : c ≤ 1 := (div_le_one hp).mpr h
  have hs : Subweight w (fun i => c*I i) :=
    fun i => ⟨mul_nonneg hc (hI i).1,(mul_le_of_le_one_left (hI i).1 hc').trans (hI i).2⟩
  have he := (complement hw hs (y:=1/5)
    (by unfold c;rw [← Finset.mul_sum,div_mul_cancel₀ _ hp.ne'];norm_num)).light_basic ce (by norm_num)
  rw [energy_scale,h0] at he
  linarith only [hr,he]

theorem degree_cap (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) (hr : density G w ≤ 3197/10000) (v : V) :
    weightedDegree G w v < 2/5 := by
  apply independent_cap hw ce hr (I:=restricted w (neighborSites G v))
  · intro i
    by_cases h : G.Adj v i <;> simp [restricted,neighborSites,h,hw.1 i]
  · exact energy_restricted_independent G w _ (neighborhood_independent G tf v)

theorem integrated_cap (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w (23/1000)) (hr : density G w ≤ 3197/10000)
    (hn : ∀ i, 0 ≤ I i) :
    interaction G w I ≤ (2/5)*(∑ i,I i) := by
  rw [interaction_eq_degree_sum,mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (degree_cap tf hw ce hr i).le (hn i)

end
end L128.Curve
#print axioms L128.Curve.independent_cap
#print axioms L128.Curve.degree_cap
#print axioms L128.Curve.integrated_cap

