import Fork.Recipes
import Fork.Batch
import Fork.Diagonal

namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Universal.Terminal Curve.Reserve
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure HalfCheck where
  xs : List RuleLine
  slack : Majorant

def HalfCheck.test (s : Stamp) (small up : Bool) (p : Blend) (A : Table) (k : HalfCheck) :=
  k.xs.all (RuleLine.test s small up p) &&
    k.slack.test s.n (atM A) (k.xs.flatMap (RuleLine.charges s small up p))

structure Joint where
  stamp : Stamp
  small : Bool
  p : Blend
  A : Table
  plus : HalfCheck
  minus : HalfCheck
  tickets : List Ticket

def Joint.test (a : Joint) (l : Slab) :=
  a.stamp.test && bounded a.stamp a.p &&
    decide (l.support.hi ≤ 3197/10000) &&
    (!a.small || decide (l.support.hi ≤ 59/200)) &&
    a.plus.test a.stamp a.small true a.p a.A &&
    a.minus.test a.stamp a.small false a.p a.A

def Joint.offer (m : Sheet) (l : Slab) (a : Joint) : Quote :=
  ⟨a.test l,output m a.stamp (atM a.A),a.tickets⟩

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {r : ℕ → V} {s : Stamp} {small up : Bool} {p : Blend} {A : Table}

theorem HalfCheck.valid (bcl : Selection.Partitions.{u}) (h : Directed G w r s small up p)
    {k : HalfCheck} (hc : k.test s small up p A=true) : 0 ≤ form s.n (s.law G w r) (atM A) := by
  rw [test,Bool.and_eq_true] at hc
  exact Majorant.sound hc.2 (RuleLine.charged bcl h hc.1)

theorem Joint.promise {m : Sheet} (bcl : Selection.Partitions.{u})
    (hm : Proof 0 410 m) (l : Slab) (a : Joint) : Promise.{u} l (offer m l a) := by
  intro V _ G w tf hw ce hr h
  simp only [offer,test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs,hp⟩,hh⟩,hl⟩,hu⟩,hd⟩ := h
  have high : (l.support.hi:ℝ) ≤ ((3197/10000:ℚ):ℝ) := by exact_mod_cast hh
  norm_num at high
  have sc : Scope G w := ⟨tf,hw,ce,hr.2.trans high⟩
  have ha : Context G w (capValue a.small) := by
    cases hx : a.small
    · simpa only [capValue,capNum,capDen,Bool.false_eq_true,if_false,Nat.cast_ofNat] using
        Context.upper sc
    · have hq : l.support.hi ≤ 59/200 := by simpa [hx] using hl
      have low : (l.support.hi:ℝ) ≤ ((59/200:ℚ):ℝ) := by exact_mod_cast hq
      norm_num at low
      simpa only [capValue,capNum,capDen,if_true,Nat.cast_ofNat] using
        Context.lower sc (hr.2.trans low)
  unfold offer
  refine project (Q:=atM a.A) hm hs tf hw ?_
  intro r hx
  have scene : Scene G w r a.stamp (capValue a.small) := ⟨ha,hs,hx⟩
  rcases le_total 0 (tot G w r (shift a.p)) with hz | hz
  · have hb : Directed G w r a.stamp a.small true a.p :=
      Directed.start scene hp (by simpa [side] using hz)
    exact HalfCheck.valid bcl hb hu
  · have hb : Directed G w r a.stamp a.small false a.p :=
      Directed.start scene hp (by simpa [side] using hz)
    exact HalfCheck.valid bcl hb hd

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Joint.promise
