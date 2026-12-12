import PetersenStability.ContactRows

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


def sided (S : Set V) (u : V) := decide (u∈S)

omit [Fintype V] in
theorem side_comp (S : Set V) (u : V) : sided Sᶜ u = !(sided S u) := by
  by_cases h : u∈S <;> simp [sided,h]

theorem minimum_comp {S : Set V} (h : IsMinimumInternalCut G w S) :
    IsMinimumInternalCut G w Sᶜ := by
  intro T
  have E : cutInternalEnergy G w Sᶜ=cutInternalEnergy G w S := by
    unfold cutInternalEnergy
    rw [compl_compl,add_comm]
  rw [E]
  exact h T

namespace Plan

variable (p : Plan G w)


def Align (S : Set V) (f : Colour) :=
  ∀a, f a=true → load (p.tinted Sᶜ a)≤1/1000

theorem aligned (S : Set V) (h : cutInternalEnergy G w S≤3/100) :
    p.Align S (majority (p.tone S)) ∧ p.Align Sᶜ (fun a=> !(majority (p.tone S) a)) := by
  have E (a : Name) := minority (p.tone_full S) (p.almost_pure S h) a
  constructor
  · intro a ha
    have H:=E a
    rw [ha,show unit true=1 from rfl,abs_of_nonpos (sub_nonpos.mpr (p.tone_full S a).2)] at H
    rw [p.tone_opposite]
    linarith only [mul_le_mul (p.mass_max a) (show 1-p.tone S a≤1/500 from by
      linarith only [H]) (sub_nonneg.mpr (p.tone_full S a).2) (by norm_num)]
  intro a ha
  have H:=E a
  have hc : majority (p.tone S) a=false:=by simpa using ha
  rw [hc,show unit false=0 from rfl,sub_zero,abs_of_nonneg (p.tone_full S a).1] at H
  rw [compl_compl,p.tone_exact]
  linarith only [mul_le_mul (p.mass_max a) H (p.tone_full S a).1 (by norm_num)]

theorem imbalance {S : Set V} {f : Colour} {a : Name} {u : V} (h : p.Align S f)
    (hu : u∈p.field a) (ha : f a=false) (j : Name) (hj : j∈N a) :
    57/1000-158/1000*((if f a=f j then 1 else 0 : ℕ):ℝ)≤
      weightedDegree G (p.tinted S j) u - weightedDegree G (p.tinted Sᶜ j) u := by
  have E : weightedDegree G (p.tinted S j) u+weightedDegree G (p.tinted Sᶜ j) u=
      weightedDegree G (p.team j) u := by
    rw [←degree_add]
    exact congrArg (fun A=>weightedDegree G A u) (split_at (p.team j) S)
  have nn (T : Set V) : ∀v,0≤p.tinted T j v := set_nn (p.team_nn j) T
  cases h' : f j
  · rw [if_pos ha]
    have d := (deg_mass G (nn Sᶜ) u).trans ((load_le (set_le (p.team_nn j) Sᶜ)).trans (p.mass_max j))
    linarith only [d,deg_nn G (nn S) u]
  rw [if_neg (show f a≠true by simp [ha])]
  linarith only [E,p.min_contact hu hj,(deg_mass G (nn Sᶜ) u).trans (h j h')]

theorem blocked {S : Set V} {f : Colour} {a : Name} {u : V} (h : p.Align S f)
    (hc : IsMinimumInternalCut G w S) (hf : Star f) (hu : u∈p.field a)
    (ha : f a=false) (hw : 0<w u) : u∉S := by
  intro hS
  have E := optimal_cut_local_degree G w Sᶜ (minimum_comp hc) u (by simpa using hS) hw
  rw [compl_compl,p.tint_degree hu,p.tint_degree hu] at E
  have H:=sum_le_sum (s:=N a) (p.imbalance h hu ha)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,neighbours.1,←mul_sum,←Nat.cast_sum,sum_sub_distrib] at H
  have K : ∑j∈N a,(if f a=f j then (1:ℕ) else 0)≤1 := by
    obtain ⟨s,b,hb⟩:=hf
    rw [funext hb]
    exact stars.2.2 _ _ _
  have K' : (((∑j∈N a,(if f a=f j then (1:ℕ) else 0)):ℕ):ℝ)≤1:=by exact_mod_cast K
  have B : weightedDegree G (restricted p.residual Sᶜ) u ≤1/2000000 :=
    (deg_mass G (set_nn p.bad_nn _) u).trans ((load_le (set_le p.bad_nn _)).trans p.left_le)
  linarith only [B,H,K',E,deg_nn G (set_nn p.bad_nn S) u]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.aligned
#print axioms L128.PetersenStability.Plan.imbalance
#print axioms L128.PetersenStability.Plan.blocked

