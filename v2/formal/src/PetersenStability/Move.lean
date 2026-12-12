import PetersenStability.Assignment

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem cover_nn {U : Family V} (h : ∀a v,0≤U a v) (v : V) :
    0≤cover U v := sum_nonneg fun a _=>h a v

theorem cover_atom {U : Family V} (h : ∀a v,0≤U a v) (a : Name) (v : V) :
    U a v≤cover U v := single_le_sum (s:=univ) (f:=fun a=>U a v) (fun a _=>h a v) (mem_univ a)

theorem load_sub {f g : V → ℝ} : load (fun v=>f v-g v)=load f-load g := sum_sub_distrib
theorem load_add {f g : V → ℝ} : load (fun v=>f v+g v)=load f+load g := sum_add_distrib

theorem cover_difference {U W : Family V} (h : ∀a v,U a v≤W a v) (i : Name) :
    load (W i)-load (U i)≤ load (cover W)-load (cover U) := by
  rw [cover_load,cover_load,←sum_sub_distrib]
  exact single_le_sum (s:=univ) (f:=fun a=>load (W a)-load (U a))
    (fun a _=>sub_nonneg.mpr (load_le (h a))) (mem_univ i)

namespace Plan

variable (p : Plan G w)


def leftOut := load p.residual
def changed := 1-load (cover p.keep)
def delta (a : Name) := load (p.team a)-1/10
def totalDiff := ∑a,|p.delta a|
def totalErr := p.totalDiff+p.leftOut
def holes := debt G p.team/2

theorem upper (a : Name) (v : V) : p.U a v≤w v := (cover_atom p.nn a v).trans (p.sub v)
theorem keep_nn (a : Name) : ∀v,0≤p.keep a v := set_nn (p.nn a) _
theorem keep_old (a : Name) : ∀v,p.keep a v≤p.U a v := set_le (p.nn a) _
theorem keep_new (a : Name) (v : V) : p.keep a v≤p.team a v := by
  by_cases h : v∈p.field a <;> simp [keep,team,restricted,h,p.upper a v]

theorem team_nn (a : Name) : ∀v,0≤p.team a v := set_nn p.hw.1 _
theorem team_le (a : Name) : ∀v,p.team a v≤w v := set_le p.hw.1 _
theorem bad_nn : ∀v,0≤p.residual v := set_nn p.hw.1 _
theorem against (v : V) : cover p.team v≤w v :=
  (le_add_of_nonneg_right (p.bad_nn v)).trans_eq (p.partition v)

theorem old_total : load (cover p.U)≤1 := (load_le p.sub).trans_eq p.hw.2

theorem teams : load (cover p.team)+p.leftOut=1 := by
  unfold leftOut
  rw [←load_add,funext p.partition]
  exact p.hw.2

theorem stale (a : Name) :
    load (p.U a)-load (p.keep a) ≤25*av (p.U a) (lossRow G p.U a) := by
  rw [←load_sub]
  unfold load av
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  by_cases h : u∈p.field a
  · rw [show p.keep a u=p.U a u from if_pos h,sub_self]
    exact mul_nonneg (by norm_num) (mul_nonneg (p.nn a u) (loss_nonneg G p.nn a u))
  rw [show p.keep a u=0 from if_neg h,sub_zero]
  have H := lt_of_not_ge (show ¬ lossRow G p.U a u ≤ 1/25 from h)
  linarith only [mul_le_mul_of_nonneg_left H.le (p.nn a u)]

theorem moved : p.changed≤1/2000000 := by
  have E := sum_le_sum (s:=univ) (fun a _=>p.stale a)
  rw [sum_sub_distrib,←mul_sum,←debt_rows] at E
  have B:=p.budget
  unfold unfilled at B
  rw [changed,cover_load]
  linarith only [B,E]

theorem left_nn : 0≤p.leftOut := load_nn p.bad_nn

theorem left_le : p.leftOut≤1/2000000 := by
  have H : load (cover p.keep) ≤ load (cover p.team) :=
    load_le fun v=>sum_le_sum fun a _=>p.keep_new a v
  have h:=p.moved
  unfold changed at h
  linarith only [H,h,p.teams]

theorem changed_old : load (cover p.U)-load (cover p.keep)≤1/2000000 := by
  have h:=p.moved
  unfold changed at h
  linarith only [p.old_total,h]

theorem changed_new : load (cover p.team)-load (cover p.keep)≤1/2000000 := by
  have h:=p.moved
  unfold changed at h
  linarith only [p.teams,p.left_nn,h]

theorem rise (a : Name) : load (p.team a)-load (p.keep a)≤1/2000000 :=
  (cover_difference p.keep_new a).trans p.changed_new

theorem fall (a : Name) : load (p.U a)-load (p.keep a)≤1/2000000 :=
  (cover_difference p.keep_old a).trans p.changed_old

theorem delta_cap (a : Name) : |p.delta a|≤21/2000000 := by
  unfold delta
  apply abs_le.mpr
  constructor
  · linarith only [p.fall a,p.old_min a,load_le (p.keep_new a)]
  linarith only [p.rise a,p.old_max a,load_le (p.keep_old a)]

theorem mass_min (a : Name) : 199979/2000000≤load (p.team a) :=
  by have h:=(abs_le.mp (p.delta_cap a)).1;unfold delta at h;linarith only [h]

theorem mass_max (a : Name) : load (p.team a)≤200021/2000000 :=
  by have h:=(abs_le.mp (p.delta_cap a)).2;unfold delta at h;linarith only [h]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.moved
#print axioms L128.PetersenStability.Plan.left_le
#print axioms L128.PetersenStability.Plan.delta_cap

