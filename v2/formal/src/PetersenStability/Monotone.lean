import PetersenStability.Metric

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem compare_box {B C : V → ℝ} (f : V → V → ℝ) (hf : ∀u v,0≤f u v)
    (hX : ∀u,0≤X u) (hY : ∀u,0≤Y u) (hB : ∀u,X u≤ B u) (hC : ∀u,Y u≤C u) :
    av X (fun u=>av Y (f u))≤av B (fun u=>av C (f u)) := by
  refine le_trans (av_mono hX (fun u=>average_cap hC (hf u))) ?_
  exact average_cap hB (fun u=>av_nn (fun v=>(hY v).trans (hC v)) (hf u))

theorem interaction_incr (G : SimpleGraph V) {B C : V → ℝ}
    (hX : ∀u,0≤X u) (hY : ∀u,0≤Y u) (hB : ∀u,X u≤ B u) (hC : ∀u,Y u≤C u) :
    interaction G X Y≤ interaction G B C := by
  rw [interaction_box,interaction_box]
  exact compare_box (fun u v=>hit G v u) (fun u v=>hit_nn _ _ _) hY hX hC hB

theorem vacancy_incr (G : SimpleGraph V) {B C : V → ℝ}
    (hX : ∀u,0≤X u) (hY : ∀u,0≤Y u) (hB : ∀u,X u≤B u) (hC : ∀u,Y u≤C u) :
    vacancy G X Y≤vacancy G B C := by
  rw [vacancy_box,vacancy_box]
  exact compare_box (fun u v=>1-hit G v u) (fun u v=>sub_nonneg.mpr (hit_le _ _ _)) hY hX hC hB

theorem total_load (U : Family V) : ∑a,∑b,load (U a)*load (U b)=(load (cover U))^2 := by
  simp only [←mul_sum,←sum_mul,cover_load,sq]

theorem debt_incr (G : SimpleGraph V) {U W : Family V} (h : ∀a v,0≤U a v)
    (hu : ∀a v,U a v≤W a v) : debt G U≤debt G W := by
  refine sum_le_sum fun a _=>sum_le_sum fun b _=>?_
  unfold debit
  split_ifs
  · exact vacancy_incr G (h a) (h b) (hu a) (hu b)
  exact le_rfl

theorem debt_extra (G : SimpleGraph V) {U W : Family V} (h : ∀a v,0≤U a v)
    (hu : ∀a v,U a v≤W a v) :
    debt G W-debt G U≤load (cover W)^2-load (cover U)^2 := by
  unfold debt
  rw [←total_load W,←total_load U,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_le_sum fun a _=>?_
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_le_sum fun b _=>?_
  unfold debit
  split_ifs
  · unfold vacancy
    linarith only [interaction_incr G (h a) (h b) (hu a) (hu b)]
  rw [sub_self]
  exact sub_nonneg.mpr (mul_le_mul (load_le (hu a)) (load_le (hu b))
    (load_nn (h b)) (load_nn fun v=>(h a v).trans (hu a v)))

theorem edit_extra (G : SimpleGraph V) {U W : Family V} (h : ∀a v,0≤U a v)
    (hu : ∀a v,U a v≤W a v) :
    edit G W-edit G U≤load (cover W)^2-load (cover U)^2 := by
  unfold edit
  rw [←total_load W,←total_load U,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_le_sum fun a _=>?_
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_le_sum fun b _=>?_
  unfold damage
  split_ifs
  · unfold vacancy
    linarith only [interaction_incr G (h a) (h b) (hu a) (hu b)]
  have K:=vacancy_incr G (h a) (h b) (hu a) (hu b)
  unfold vacancy at K
  linarith only [K]

theorem cut_product (tf : TriangleFree G) (hX : ∀u,0≤X u) (hY : ∀u,0≤Y u)
    (z : V) : weightedDegree G X z*weightedDegree G Y z≤vacancy G X Y := by
  rw [vacancy_box]
  have E : weightedDegree G X z*weightedDegree G Y z=
    av Y (fun v=>av X (fun u=>hit G z u*hit G z v)) := by
    simp only [av_scale,av_mul]
    rw [←hit_mass,←hit_mass]
    rfl
  rw [E]
  apply av_mono hY
  intro v
  apply av_mono hX
  intro u
  by_cases a : G.Adj z u
  · by_cases b : G.Adj z v
    · have h : ¬G.Adj u v:=fun c=>tf z u v a c b.symm
      norm_num [hit,a,b,h]
    have K:=hit_le G u v
    rw [show hit G z v=0 by simp [hit,b],mul_zero]
    exact sub_nonneg.mpr K
  rw [show hit G z u=0 by simp [hit,a],zero_mul]
  exact sub_nonneg.mpr (hit_le _ _ _)


end
end L128.PetersenStability
#print axioms L128.PetersenStability.debt_extra
#print axioms L128.PetersenStability.edit_extra
#print axioms L128.PetersenStability.cut_product

