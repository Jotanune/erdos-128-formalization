import Projection.Deposit.Axis
import Fork.Flow
import Projection.Deposit.Envelope

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}

namespace Deposit

open Universal Universal.Price Curve.Reserve
structure Chart where
  stamp : Fork.Stamp
  west : Bool
  sc : Bool
  weak : Bool
  n : ℕ
  codes : Array ℕ
  ranks : Array ℕ
  x : Array ℕ
  q : Array ℕ
  left : ℕ
  right : ℕ

namespace Chart
def lo (s : Chart) : ℕ := if s.west then 1840 else 2950
def hi (s : Chart) : ℕ := if s.west then 2950 else 3197
def Δ (s : Chart) := s.hi-s.lo
def den (s : Chart) : ℕ := if s.sc then 200000000 else 20000
def mark (s : Chart) (b : Bool) := if b then s.left else s.right
def code (s : Chart) (i : ℕ) := s.codes[i]?.getD 0
def rank (s : Chart) (m : ℕ) := s.ranks[m]?.getD 0
def part (s : Chart) (b : Bool) (i : ℕ) :=
  if b then s.x[i]?.getD 0 else s.den-s.x[i]?.getD 0
def column (s : Chart) (k m : ℕ) :=
  let i:=s.rank m
  let d:=s.part true i
  let r:=s.part false i
  let A:=if m.testBit s.left then d else 0
  let B:=if m.testBit s.right then r else 0
  if k<20 then
    if s.sc then
      if k=1 then d else if k=2 then s.q[i]?.getD 0
      else if k=3 then A else if k=4 then B else s.den
    else if k=i then s.den else 0
  else if k=27 then d else if k=28 then r else if k=29 then d-A
  else if k=30 then r-B else if k=32 then A else if k=33 then B
  else s.den
def deposit (s : Chart) (k : ℕ) : Fork.Blend :=
  ⟨s.den,Fork.pack 16 fun m=>s.column k m⟩
def test (s : Chart) :=
  s.stamp.test && decide (s.n≤20 ∧ s.left<4 ∧ s.right<4) &&
   (each 16 fun m=>if s.stamp.valid m then decide (s.rank m<s.n ∧ s.code (s.rank m)=m ∧
     s.x[s.rank m]?.getD 0≤s.den ∧ s.q[s.rank m]?.getD 0≤s.den) else true)
theorem den_pos (s : Chart) : 0<s.den := by unfold den;split <;> decide
theorem delta (s : Chart) : 0<s.Δ ∧ s.lo+s.Δ=s.hi := by
  cases h:s.west <;> norm_num [Δ,lo,hi,h]
theorem entry (s : Chart) (k m : ℕ) (hm : m<16) :
    (s.deposit k).entry m=(s.column k m:ℝ)/s.den := by
  simp only [deposit,Fork.Blend.entry,Fork.at_pack _ hm,Fork.Blend.den_mk _ s.den_pos,
    Int.cast_natCast]
theorem side (s : Chart) (b : Bool) :
    s.mark b=(if b then s.left else s.right) := rfl
end Chart

def side (b : Bool) : ℕ := if b then 27 else 28
def star (b : Bool) : ℕ := if b then 32 else 33
def spare (b : Bool) : ℕ := if b then 29 else 30
def cost (b : Bool) : ℕ := if b then 21 else 22
def charge (b : Bool) : ℕ := if b then 23 else 24
def cross (b : Bool) : ℕ := if b then 25 else 26

structure Rooted (s : Chart) {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V→ℝ)
    (r : ℕ→V) : Prop where
  localTest : s.test=true
  live : Fork.Scene G w r s.stamp (2/5)
  sel : Curve.SelectionLaw G
  low : (s.lo:ℝ)≤10000*density G w
  high : 10000*density G w≤s.hi

abbrev load (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V) (k : ℕ) :=
  Fork.load G w r (s.deposit k)
abbrev tot [Fintype V] (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V) (k : ℕ) :=
  Fork.tot G w r (s.deposit k)
def slotPair (k : ℕ) :=
  if k=21 then (27,27) else if k=22 then (28,28)
  else if k=23 then (29,29) else if k=24 then (30,30)
  else if k=25 then (28,29) else (27,30)
def clock (s : Chart) (ρ : ℝ) := (10000*ρ-s.lo)/s.Δ
def field [Fintype V] (s : Chart) (G : SimpleGraph V) (w : V→ℝ) (r : ℕ→V) : Assignment :=
  fun i=>if i<20 then tot s G w r i else if i=20 then
    (if s.sc then clock s (density G w) else 2*clock s (density G w)-1)
    else interaction G (load s G w r (slotPair i).1) (load s G w r (slotPair i).2)

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Chart.den_pos
#print axioms L128.Bound23.Price.Projection.Deposit.Chart.delta
#print axioms L128.Bound23.Price.Projection.Deposit.Chart.entry
#print axioms L128.Bound23.Price.Projection.Deposit.Chart.side
