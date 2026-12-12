import PetersenStability.Tariffs

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Plan

variable (p : Plan G w)


def calls (v : V) (a : Name) : Bool := decide (1/10000 < weightedDegree G (p.U a) v)

def contact (v : V) (a : Name) := weightedDegree G (p.team a) v

def shortened (v : V) (a : Name) :=
  if p.calls v a then min 1 (10*p.contact v a) else 0

theorem call_set (v : V) : Pairable (p.calls v) := by
  intro a ha b h
  have E := of_decide_eq_true ha
  apply decide_eq_false
  intro F
  have L := mul_lt_mul_of_pos_left F (lt_trans (by norm_num) E)
  linarith only [L,E,p.product_bound h v]

theorem shortened_box (v : V) (a : Name) : 0≤p.shortened v a ∧ p.shortened v a ≤1 := by
  unfold shortened
  split
  · have H : 0≤p.contact v a := deg_nn _ (p.team_nn a) _
    exact ⟨le_min zero_le_one (by linarith only [H]),min_le_left _ _⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem shortened_support (v : V) : ∃ J:Bucket,∀a,active J a=false → p.shortened v a=0 := by
  rcases independent_types (p.calls v) (p.call_set v) with ⟨s,h⟩|⟨k,h⟩
  · refine ⟨.inl s,fun a ha=>if_neg ?_⟩
    exact fun e=>Bool.noConfusion (ha.symm.trans (h a e))
  refine ⟨.inr k,fun a ha=>if_neg ?_⟩
  exact fun e=>Bool.noConfusion (ha.symm.trans (decide_eq_true (h a e)))

theorem shortened_diff (v : V) (a : Name) :
    p.shortened v a/10≤p.contact v a∧ p.contact v a≤p.shortened v a/10+201/2000000 := by
  unfold shortened contact
  split_ifs with h
  · constructor
    · linarith only [min_le_right (1:ℝ) (10*weightedDegree G (p.team a) v)]
    rw [min_def]
    split <;> linarith only [p.mass_max a,deg_mass G (p.team_nn a) v]
  have E := le_of_not_gt (fun z=>h (decide_eq_true z))
  constructor
  · linarith only [deg_nn G (p.team_nn a) v]
  linarith only [E,p.gained_contact a v]

theorem shortened_below (v : V) (k : Name) (hv : v∈p.bad)
    (hs : ∀a,active (.inr k) a=false → p.shortened v a=0) :
    ∑a,p.shortened v a ≤ 2604/1000 := by
  have E : ∑a,p.shortened v a=∑a∈N k,p.shortened v a := by
    symm
    exact sum_subset (subset_univ _) fun a _ ha=>hs a (decide_eq_false (mt mem_N.mpr ha))
  have D : 1/25<lossRow G p.U k v:= lt_of_not_ge (hv k)
  have L (a : Name) : (load (p.U a)-weightedDegree G (p.U a) v)+p.shortened v a/10 ≤
      200021/2000000 := by
    have H: p.shortened v a/10 ≤weightedDegree G (p.team a) v:=(p.shortened_diff v a).1
    linarith only [H,p.gained_contact a v,p.old_max a]
  have F:=sum_le_sum (s:=N k) (fun a _=>L a)
  rw [sum_add_distrib,←sum_div,sum_const,neighbours.1,nsmul_eq_mul] at F
  rw [E]
  unfold lossRow at D
  push_cast at F
  linarith only [D,F]

theorem minimum_reward (v : V) (hv : v∈p.bad) (s : Fin 5) (l b : Bool) (J : Bucket)
    (hs : ∀a,active J a=false → p.shortened v a=0) :
    33/1000≤reward s l b J (p.shortened v) := by
  cases J with
  | inl i=>norm_num [reward,normal]
  | inr k=>
    unfold reward
    split
    · linarith only [p.shortened_below v k hv hs]
    norm_num

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.call_set
#print axioms L128.PetersenStability.Plan.shortened_below
#print axioms L128.PetersenStability.Plan.minimum_reward

