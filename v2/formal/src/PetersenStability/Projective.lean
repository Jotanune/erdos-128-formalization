import PetersenStability.Regular

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}

def pd (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u v : V) :=
  min (dist G X x (plus u) (plus v)) (1-dist G X x (plus u) (plus v))

def inner (G : SimpleGraph V) (X Y : V → ℝ) (x : ℝ) (u : V) :=
  {z | z∈good G X Y x ∧ pd G X x u z≤1/100}

theorem pd_symm (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u v : V) :
    pd G X x u v=pd G X x v u := by unfold pd;rw [dist_symm]

theorem pd_diag (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u : V) :
    pd G X x u u=0 := by unfold pd;rw [dist_diag];norm_num

theorem pd_le (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u v : V) :
    pd G X x u v ≤dist G X x (plus u) (plus v) := min_le_left _ _

theorem pd_alt (G : SimpleGraph V) (X : V → ℝ) (x : ℝ) (u v : V) :
    pd G X x u v ≤1-dist G X x (plus u) (plus v) := min_le_right _ _

namespace Near

variable (p : Near G w X Y ε x y)
include p

theorem pd_nn (u v : V) : 0≤pd G X x u v :=
  le_min (p.d0 _ _) (sub_nonneg.mpr (p.d1 _ _))

theorem pd_tri (u z v : V) : pd G X x u v ≤pd G X x u z+pd G X x z v := by
  let a := plus u
  let b := plus z
  let c := plus v
  have E := p.tri a b c
  have E' := p.tri a b (flip c)
  have F := p.tri a (flip b) c
  have F' := p.tri a (flip b) (flip c)
  rw [p.inv,p.inv] at E'
  rw [p.inv,p.rev] at F
  rw [p.inv,p.inv,p.swap] at F'
  unfold pd
  rw [min_def (dist G X x (plus u) (plus z)),min_def (dist G X x (plus z) (plus v))]
  split_ifs
  · exact (min_le_left _ _).trans E
  · exact (min_le_right _ _).trans E'
  · exact (min_le_right _ _).trans F'
  · exact (min_le_left _ _).trans F

theorem corr_cap {u z : V} {t : ℝ} (h : pd G X x u z ≤t) (ht : t≤1/2) :
    (1-2*t)^2 ≤corr G X x u z^2 := by
  rw [p.corr_eq]
  rcases min_le_iff.mp h with o|o
  · exact pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [o]) 2
  rw [←neg_sq (1-2*dist G X x (plus u) (plus z))]
  exact pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [o]) 2

theorem inner_vol {u : V} (hu : u∈good G X Y x) : 178/1000≤vol Y (inner G X Y x u) := by
  obtain ⟨A,B⟩ := p.both_balls hu
  let s := good G X Y x ∩ ball G X x (plus u) (1/100)
  let t := good G X Y x ∩ ball G X x (flip (plus u)) (1/100)
  have H (v : V) : ind s v+ind t v≤ ind (inner G X Y x u) v := by
    by_cases v0 : v∈s
    · have h0 : dist G X x (plus u) (plus v)≤1/100 := v0.2
      have nv : v∉t := by
        intro h
        have h1 : dist G X x (flip (plus u)) (plus v)≤1/100 := h.2
        rw [p.rev] at h1
        linarith only [h1,h0]
      rw [ind_in v0,ind_out nv,ind_in (show v∈inner G X Y x u from
        ⟨v0.1,(pd_le G X x u v).trans h0⟩),add_zero]
    rw [ind_out v0,zero_add]
    by_cases v1 : v∈t
    · have h1 : dist G X x (flip (plus u)) (plus v)≤1/100 := v1.2
      rw [p.rev] at h1
      rw [ind_in v1,ind_in (show v∈inner G X Y x u from
        ⟨v1.1,(pd_alt G X x u v).trans h1⟩)]
    rw [ind_out v1]
    exact ind_nn _ _
  have K := av_mono p.d.right H
  rw [av_add] at K
  change vol Y s + vol Y t≤vol Y (inner G X Y x u) at K
  change _ ≤vol Y s at A
  change _ ≤vol Y t at B
  linarith only [A,B,K]

end Near

end
end L128.PetersenStability
#print axioms L128.PetersenStability.Near.pd_tri
#print axioms L128.PetersenStability.Near.corr_cap
#print axioms L128.PetersenStability.Near.inner_vol

