import Selection.Middle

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

/-- The degree of each site is at most the quota of one. -/
structure Small (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) : Prop
  extends UnitData G H k s where
  hk : 3 ≤ k

def delta (G : SimpleGraph V) (H : V → ℝ) (s : ℝ) (v : V) :=
  weightedDegree G H v-s

def tilt (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v : V) :=
  (k-weightedDegree G H v)/(k-s)

def prob (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v : V) :=
  unit H k v*tilt G H k s v

def displacement (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v x : V) :=
  (1/tilt G H k s v)*(side G H v x - weightedDegree G H v * unit H k x)

def drift (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (x : V) :=
  unit H k x*delta G H s x

def strength (s : ℝ) := 2/max 3 (5-3*s)

def atom (G : SimpleGraph V) (H : V → ℝ) (k s : ℝ) (v x : V) :=
  unit H k x + strength s * (displacement G H k s v x-drift G H k s x)

theorem Small.norm (h : Small G H k s) : Normalized (unit H k) :=
  unit_normalized h.hn h.hm h.hp

theorem Small.mean (h : Small G H k s) : lawMean (unit H k) (weightedDegree G H) = s := by
  simp only [lawMean,unit,mul_assoc,←mul_sum,h.toUnitData.mean]
  have hp := h.hp
  field_simp

theorem Small.energy_scaled (h : Small G H k s) : 2*k*Erdos128.energy G (unit H k)=s := by
  unfold unit
  rw [energy_scale,show Erdos128.energy G H=k*s/2 by linarith only [h.he]]
  have hp := h.hp
  field_simp
  ring

theorem Small.margin (h : Small G H k s) : 0 < k-s := by linarith only [h.hk,h.range.2]

theorem Small.pos (h : Small G H k s) (v : V) : 0 < k-weightedDegree G H v := by
  linarith only [h.hk,h.hd v]

theorem Small.tilt_pos (h : Small G H k s) (v : V) : 0 < tilt G H k s v :=
  div_pos (h.pos v) h.margin

theorem Small.probability (h : Small G H k s) : Normalized (prob G H k s) := by
  refine ⟨fun v=>mul_nonneg (h.norm.1 v) (h.tilt_pos v).le,?_⟩
  change lawMean (unit H k) (fun v=>(k-weightedDegree G H v)/(k-s))=1
  rw [mean_div,lawMean_sub,lawMean_const h.norm,h.mean,div_self h.margin.ne']

theorem Small.delta_avg (h : Small G H k s) : lawMean (unit H k) (delta G H s) = 0 := by
  unfold delta
  rw [lawMean_sub,lawMean_const h.norm,h.mean,sub_self]

theorem Small.displacement_mass (h : Small G H k s) (v : V) :
    ∑ x,displacement G H k s v x=0 := by
  unfold displacement
  rw [←mul_sum,sum_sub_distrib,←mul_sum,h.norm.2,mul_one,
    show ∑ x, side G H v x = weightedDegree G H v by rfl,sub_self,mul_zero]

theorem Small.displacement_avg (h : Small G H k s) (x : V) :
    lawMean (prob G H k s) (fun v=>displacement G H k s v x)=drift G H k s x := by
  have he : lawMean (unit H k) (fun v=>side G H v x) =
      weightedDegree G H x*unit H k x := by
    unfold lawMean weightedDegree
    rw [sum_mul]
    apply sum_congr rfl
    intro v _
    simp [unit,side,restricted,neighborSites,G.adj_comm v x,ite_mul,mul_ite,mul_left_comm,mul_comm]
  have hp (v : V) : prob G H k s v*displacement G H k s v x =
      unit H k v*(side G H v x-weightedDegree G H v*unit H k x) := by
    have hg := h.tilt_pos v
    unfold prob displacement
    field_simp
    ring
  have hr : lawMean (prob G H k s) (fun v=>displacement G H k s v x)=
      lawMean (unit H k) (fun v=>side G H v x-weightedDegree G H v*unit H k x) :=
    sum_congr rfl fun v _=>hp v
  rw [hr,lawMean_sub,he,mean_right,h.mean]
  unfold drift delta
  ring

theorem Small.atom_mass (h : Small G H k s) (v : V) : ∑ x,atom G H k s v x=1 := by
  have hz : ∑ x, drift G H k s x=0 := h.delta_avg
  simp only [atom,sum_add_distrib,←mul_sum,sum_sub_distrib,h.norm.2,h.displacement_mass,hz]
  ring

theorem Small.atom_avg (h : Small G H k s) (x : V) :
    lawMean (prob G H k s) (fun v=>atom G H k s v x)=1/k*H x := by
  unfold atom
  rw [lawMean_add,lawMean_smul,lawMean_sub,lawMean_const h.probability,
    lawMean_const h.probability,h.displacement_avg,sub_self,mul_zero,add_zero]
  rfl

end
end L128.Selection
#print axioms L128.Selection.Small.norm
#print axioms L128.Selection.Small.mean
#print axioms L128.Selection.Small.energy_scaled
#print axioms L128.Selection.Small.margin
#print axioms L128.Selection.Small.pos
#print axioms L128.Selection.Small.tilt_pos
#print axioms L128.Selection.Small.probability
#print axioms L128.Selection.Small.delta_avg
#print axioms L128.Selection.Small.displacement_mass
#print axioms L128.Selection.Small.displacement_avg
#print axioms L128.Selection.Small.atom_mass
#print axioms L128.Selection.Small.atom_avg
