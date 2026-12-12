import Selection.Feasible

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {k s : ℝ}

def eta (G : SimpleGraph V) (H : V → ℝ) (s : ℝ) (v : V) :=
  H v*delta G H s v

def gamma (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v : V) :=
  unit H k v*(weightedDegree G H v/tilt G H k s v)

def moment (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) : ℝ :=
  lawMean (unit H k) (fun v=>weightedDegree G H v^2/tilt G H k s v)

theorem Small.center_energy (h : Small G H k s) :
    2*k*lawMean (prob G H k s) (fun v=>energy G (atom G H k s v)) =
      s + strength s^2*(2*k*lawMean (prob G H k s)
        (fun v=>energy G (displacement G H k s v))-2*k*energy G (drift G H k s)) := by
  have hlin : lawMean (prob G H k s) (fun v=>interaction G (unit H k)
      (fun x=>displacement G H k s v x-drift G H k s x))=0 := by
    rw [mean_interaction]
    simp only [lawMean_sub,h.displacement_avg,lawMean_const h.probability,sub_self,interaction_zero]
  have hquad : lawMean (prob G H k s) (fun v=>interaction G (displacement G H k s v)
      (drift G H k s))=2*energy G (drift G H k s) := by
    simp_rw [interaction_symm G _ (drift G H k s)]
    rw [mean_interaction]
    simp only [h.displacement_avg,interaction_self]
  unfold atom
  simp only [energy_affine,energy_sub,lawMean_add,lawMean_smul,lawMean_sub,
    lawMean_const h.probability,hlin,hquad]
  linarith only [h.energy_scaled]

theorem centered_second (G : SimpleGraph V) (H : V → ℝ) (s : ℝ) (v : V) :
    neighborSecondDegree G H v =
      s*weightedDegree G H v + weightedDegree G (eta G H s) v := by
  unfold neighborSecondDegree weightedDegree
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  unfold eta delta weightedDegree
  split_ifs
  · ring
  · ring

theorem Small.raw_energy (h : Small G H k s) (tf : TriangleFree G) (v : V) :
    2*k*energy G (fun x=>side G H v x-weightedDegree G H v*unit H k x) =
      -(s*weightedDegree G H v^2)-2*weightedDegree G H v*weightedDegree G (eta G H s) v := by
  have he : interaction G (side G H v) (unit H k) = (1/k)*neighborSecondDegree G H v := by
    unfold unit side
    rw [interaction_scale,interaction_symm,interaction_neighborhood]
  rw [energy_sub,interaction_scale,he,energy_scale,(neigh_split tf h.hn h.hm v).indep,
    centered_second G H s]
  have hp := h.hp
  have hi : energy G (unit H k)=s/(2*k) :=
    (eq_div_iff (by positivity)).mpr (by linarith only [h.energy_scaled])
  rw [hi]
  field_simp
  ring

theorem Small.row_energy (h : Small G H k s) (tf : TriangleFree G) :
    2*k*lawMean (prob G H k s) (fun v=>energy G (displacement G H k s v)) =
      -s*moment G H k s-2*interaction G (eta G H s) (gamma G H k s) := by
  unfold moment
  rw [interaction_eq_degree_sum,lawMean,lawMean,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  unfold prob displacement gamma
  rw [energy_scale]
  have hg := h.tilt_pos v
  have he := h.raw_energy tf v
  field_simp
  linarith only [congrArg (fun x=>x*unit H k v*tilt G H k s v^3) he]

end
end L128.Selection
#print axioms L128.Selection.Small.center_energy
#print axioms L128.Selection.centered_second
#print axioms L128.Selection.Small.raw_energy
#print axioms L128.Selection.Small.row_energy
