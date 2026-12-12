import PetersenStability.Budget

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem scale_load (q : ℝ) (A : V → ℝ) : load (fun v=>q*A v)=q*load A :=
  (mul_sum _ _ _).symm

theorem couple_extend (hw : Normalized w) {U : Family V}
    (hn : ∀a v,0≤U a v) (sub : ∀v,cover U v≤w v) (cap : ∀a,load (U a)≤1/10) :
    ∃W,Coupling w W ∧ ∀a v,U a v≤W a v := by
  let r v:=w v-cover U v
  let f a:=1/10-load (U a)
  let t:=1-load (cover U)
  have f0 (a) : 0≤f a:=sub_nonneg.mpr (cap a)
  have r0 (v) : 0≤r v:=sub_nonneg.mpr (sub v)
  have rm : load r=t:=by unfold r t;rw [load_sub,show load w=1 from hw.2]
  have fm : (∑a,f a)=t:=by unfold f t;rw [sum_sub_distrib,ten_total,cover_load];ring
  have t0 : 0≤t:=rm ▸ load_nn r0
  rcases t0.eq_or_lt with h|h
  · have er v : r v≤load r:=single_le_sum (s:=univ) (f:=r) (fun u _=>r0 u) (mem_univ v)
    have ef a : f a≤∑a,f a:=single_le_sum (s:=univ) (f:=f) (fun u _=>f0 u) (mem_univ a)
    refine ⟨U,⟨hn,?_,?_⟩,fun _ _=>le_rfl⟩
    · intro v
      have E:= (er v).trans_eq rm
      unfold r at E
      linarith only [E,h,sub v]
    intro a
    have E:= (ef a).trans_eq fm
    unfold f at E
    linarith only [E,h,cap a]
  let W : Family V:=fun a v=>U a v+f a/t*r v
  have hu (a v) : U a v≤W a v :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg (f0 a) t0) (r0 v))
  refine ⟨W,⟨fun a v=>(hn a v).trans (hu a v),?_,?_⟩,hu⟩
  · intro v
    unfold cover W
    rw [sum_add_distrib,←sum_mul,←sum_div,fm,div_self h.ne',one_mul]
    change cover U v+r v=w v
    unfold r
    ring
  intro a
  unfold W
  rw [load_add,scale_load,rm,div_mul_cancel₀ _ h.ne']
  unfold f
  ring

namespace Plan

variable (p : Plan G w)


def clipped (a : Name) (v : V) :=
  min (load (p.team a)) (1/10)/load (p.team a)*p.team a v

theorem clipped_nn (a : Name) (v : V) : 0≤p.clipped a v :=
  mul_nonneg (div_nonneg (le_min (p.mass_ok a).le (by norm_num)) (p.mass_ok a).le)
    (p.team_nn a v)

theorem clip_le (a : Name) (v : V) : p.clipped a v≤p.team a v :=
  mul_le_of_le_one_left (p.team_nn a v) ((div_le_one (p.mass_ok a)).mpr (min_le_left _ _))

theorem clip_mass (a : Name) :
    load (p.clipped a)=min (load (p.team a)) (1/10) := by
  unfold clipped
  rw [scale_load,div_mul_cancel₀ _ (p.mass_ok a).ne']

theorem clip_sub (v : V) : cover p.clipped v≤w v :=
  le_trans (sum_le_sum (fun a _=>p.clip_le a v)) (p.against v)

theorem clip_total : 2*load (cover p.clipped)=2-p.totalErr := by
  have H (a : Name) : 2*load (p.clipped a)=1/5+p.delta a-|p.delta a| := by
    rw [p.clip_mass]
    unfold delta
    rcases le_total (load (p.team a)) (1/10) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [cover_load,mul_sum]
  simp only [H,sum_sub_distrib,sum_add_distrib,ten_total,p.deviations,totalErr,totalDiff]
  ring

theorem damage_eq (a b : Name) :
    damage G p.clipped a b=debit G p.clipped a b := by
  unfold damage debit
  split_ifs with h
  · rfl
  have E := interaction_incr G (p.clipped_nn a) (p.clipped_nn b) (p.clip_le a) (p.clip_le b)
  rw [p.no_adjacency h] at E
  exact le_antisymm E (interaction_nn _ (p.clipped_nn a) (p.clipped_nn b))

theorem distance : dOne G w ≤ p.totalErr+2*p.holes := by
  obtain ⟨W,hW,hu⟩:=couple_extend p.hw p.clipped_nn p.clip_sub
    (fun a=>by rw [p.clip_mass]; exact min_le_right _ _)
  have H:=edit_extra G p.clipped_nn hu
  rw [funext hW.2.1,show load w=1 from p.hw.2] at H
  have E : edit G p.clipped=debt G p.clipped :=
    sum_congr rfl fun a _=>sum_congr rfl fun b _=>p.damage_eq a b
  rw [E] at H
  unfold holes
  linarith only [H,p.clip_total,dOne_le G hW,debt_incr G p.clipped_nn p.clip_le,
    sq_nonneg (load (cover p.clipped)-1)]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.couple_extend
#print axioms L128.PetersenStability.Plan.clip_total
#print axioms L128.PetersenStability.Plan.distance

