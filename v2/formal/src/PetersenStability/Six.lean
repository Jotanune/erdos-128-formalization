import PetersenStability.Three

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


abbrev Angle := Fin 3 × Bool
theorem opp_neq (a : Angle) : flip a≠a := by
  intro h
  have H := congrArg Prod.snd h
  simp [flip] at H

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


def base (a : Angle) : Site V := (c.point a.1,a.2)
def zone (a : Angle) := ball G X x (c.base a) (1/25)
def mass (a : Angle) := vol Y (c.zone a)
def weight (a : Angle) := restricted Y (c.zone a)
def rest : Set V := {v | ∀a,v∉c.zone a}

theorem weight_mass (a : Angle) : (∑v,c.weight a v)=c.mass a := vol_eq Y _

theorem base_flip (a : Angle) : c.base (flip a)=flip (c.base a) := rfl
theorem base_plus (i : Fin 3) : c.base (plus i)=plus (c.point i) := rfl

include p

theorem zone_lower (a : Angle) : 89/1000≤c.mass a := by
  obtain ⟨i,f⟩:=a
  have ha := p.both_balls (c.valid i)
  cases f
  · refine ha.1.trans (vol_mono p.d.right ?_)
    intro v hv
    exact le_trans (a:=dist G X x (c.base (i,false)) (plus v)) (b:=1/100) (c:=1/25) hv.2 (by norm_num)
  refine ha.2.trans (vol_mono p.d.right ?_)
  intro v hv
  exact le_trans (a:=dist G X x (c.base (i,true)) (plus v)) (b:=1/100) (c:=1/25) hv.2 (by norm_num)

theorem base_apart {a b : Angle} (ne : a≠b) :
    3/25<dist G X x (c.base a) (c.base b) := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  by_cases ij : i=j
  · subst j
    cases r <;> cases s
    · exact (ne rfl).elim
    · change 3/25<dist G X x (plus (c.point i)) (flip (plus (c.point i)))
      rw [p.inv,dist_diag]
      norm_num
    · change 3/25<dist G X x (flip (plus (c.point i))) (plus (c.point i))
      rw [p.rev,dist_diag]
      norm_num
    exact (ne rfl).elim
  have A := lt_of_lt_of_le (c.apart i j ij) (pd_le G X x _ _)
  have B := lt_of_lt_of_le (c.apart i j ij) (pd_alt G X x _ _)
  cases r <;> cases s
  · exact A
  · rw [show c.base (j,true)=flip (plus (c.point j)) from rfl,p.inv]
    exact B
  · rw [show c.base (i,true)=flip (plus (c.point i)) from rfl,p.rev]
    exact B
  rw [show c.base (i,true)=flip (plus (c.point i)) from rfl,
    show c.base (j,true)=flip (plus (c.point j)) from rfl,p.swap]
  exact A

theorem unique {a b : Angle} {v : V} (h : v∈c.zone a) (h' : v∈c.zone b) : a=b := by
  by_contra ne
  have H := p.tri (c.base a) (plus v) (c.base b)
  rw [dist_symm G X x (plus v) (c.base b)] at H
  change dist G X x (c.base a) (plus v)≤1/25 at h
  change dist G X x (c.base b) (plus v)≤1/25 at h'
  linarith only [H,h,h',c.base_apart p ne]

theorem far {a b : Angle} {u v : V} (hu : u∈c.zone a) (hv : v∈c.zone b)
    (ne : b≠flip a) : 1/25≤dist G X x (plus u) (flip (plus v)) := by
  have ne' : a≠flip b := fun he=>ne (by rw [he,flip_flip])
  have A := c.base_apart p ne'
  have B := p.tri (c.base a) (plus u) (c.base (flip b))
  have C := p.tri (plus u) (flip (plus v)) (c.base (flip b))
  rw [c.base_flip,p.swap,dist_symm G X x (plus v) (c.base b)] at C
  rw [c.base_flip] at A B
  change dist G X x (c.base a) (plus u)≤1/25 at hu
  change dist G X x (c.base b) (plus v)≤1/25 at hv
  linarith only [A,B,C,hu,hv]

theorem away {v : V} (h : v∈c.rest) (i : Fin 3) : 1/25<pd G X x (c.point i) v := by
  refine lt_min (lt_of_not_ge (h (plus i))) ?_
  rw [←p.rev]
  exact lt_of_not_ge (h (flip (plus i)))

theorem rest_far {u v : V} (hu : u∈c.rest) (hv : v∈good G X Y x) :
    1/50≤ dist G X x (plus u) (flip (plus v)) := by
  obtain ⟨i,hi⟩ := c.cover v hv
  have K := p.pd_tri (c.point i) v u
  rw [pd_symm G X x v u] at K
  rw [p.inv]
  linarith only [K,c.away p hu i,hi,pd_alt G X x u v]

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Centers.zone_lower
#print axioms L128.PetersenStability.Centers.unique
#print axioms L128.PetersenStability.Centers.far
#print axioms L128.PetersenStability.Centers.rest_far

