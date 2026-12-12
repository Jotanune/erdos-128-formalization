import Projection.Deposit.Sound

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

structure Payment where
  index : ℕ
  frame : Array Basis
  factors : List Factor
structure Block where
  guards : Guards
  charges : List Payment
structure Policy where
  chart : Chart
  table : List Witness
  plus : Block
  minus : Block

def Payment.apply (p : Payment) (F : Array Form) :=
  terms (fun i=>p.frame[i]?.getD []) (F[p.index]?.getD []) p.factors
def aggregate (F : Array Form) (p : List Payment) :=
  cat (p.map fun a=>a.apply F)
def Block.total (k : Block) (s : Chart) (b : Bool) :=
  aggregate (clauses s b k.guards).toArray k.charges
def Policy.pick (d : Policy) (b : Bool) := if b then d.plus else d.minus
def Policy.inspect (d : Policy) (b : Bool) :=
  identical (branch d.table b) ((d.pick b).total d.chart b)
def Policy.passed (d : Policy) := d.inspect true && d.inspect false
def Policy.paper (d : Policy) := envelope d.table d.chart.sc

theorem aggregate_nonnegative {x : Assignment} {F : List Form} (hf : AllValid x F)
    (p : List Payment) : 0≤value x (aggregate F.toArray p) := by
  induction p with
  | nil=>exact le_rfl
  | cons a t ih=>
    change 0≤value x (a.apply F.toArray+aggregate F.toArray t)
    rw [value_add]
    apply add_nonneg _ ih
    simp only [Payment.apply,List.getElem?_toArray]
    exact pay x _ (hf.get a.index) _

theorem Policy.earned [Fintype V] {r : ℕ→V} {d : Policy} (hd : d.passed=true)
    (h : Rooted d.chart G w r) :
    0≤value (field d.chart G w r) d.paper := by
  obtain ⟨b,hu⟩:=h.either
  have hc : d.inspect b=true := by
    simp only [passed,Bool.and_eq_true] at hd
    cases b
    · exact hd.2
    · exact hd.1
  apply le_trans _ (envelope_ok h.positive d.table b)
  rw [identical_value hc]
  exact aggregate_nonnegative (h.sound b hu _) _

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.aggregate_nonnegative
#print axioms L128.Bound23.Price.Projection.Deposit.Policy.earned
