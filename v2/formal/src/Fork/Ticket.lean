import Fork.Project
import Price.Check

namespace L128.Bound23.Price.Fork
open Erdos128 Host Host.Plain Flags Lanes Universal Universal.Terminal Cover
set_option maxHeartbeats 1500000

structure Ticket where
  den : ℕ
  weights : Array ℕ

def Ticket.w (q : Ticket) (i : ℕ) := q.weights[i]?.getD 0

def Ticket.check (q : Ticket) (s : Slab) (y : Row) (x : Lanes.Term) :=
  decide (0<q.den) && each s.panel.nodes fun i => each 410 fun j =>
    (q.den:ℤ)*readCell x i j == q.w i*atI y j

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {s : Slab} {q : Ticket} {y : Row} {x : Lanes.Term}

def Ticket.rate (q : Ticket) (s : Slab) (t : ℝ) :=
  ∑ i ∈ Finset.range s.panel.nodes, Nodes.prob (s.panel.nodes-1) t i * (q.w i:ℝ)

theorem Ticket.convert (hc : q.check s y x = true) (t : ℝ) (j : ℕ) (hj : j<410) :
    (q.den:ℝ)*nodeValue s x t j=q.rate s t*(atI y j:ℝ) := by
  simp only [check,Bool.and_eq_true,each_iff,beq_iff_eq] at hc
  rw [nodeValue,rate,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : (q.den:ℝ)*readCell x i j=(q.w i:ℝ)*atI y j := by
    exact_mod_cast hc.2 i (Finset.mem_range.mp hi) j hj
  rw [mul_left_comm,h,mul_assoc]

theorem Ticket.sound (hc : q.check s y x = true) (hl : s.support.lo<s.support.hi)
    (hs : s.panel.hosts=410) (tf : TriangleFree G)
    (hr : Holds s.support (density G w)) (h : 0 ≤ earns tf w y) :
    0 ≤ valueAt s tf w x := by
  apply from_read tf w hs
  let t := time s (density G w)
  have he : (q.den:ℝ)*averaged s tf w x=q.rate s t*earns tf w y := by
    rw [averaged,earns,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 410 := Finset.mem_range.mp hj
    rw [mul_left_comm,q.convert hc t j hj',mul_left_comm]
  have hp : (0:ℝ) < q.den := by
    exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero,he]
  obtain ⟨hl',hu',_⟩ := coordinate hl hr
  apply mul_nonneg _ h
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nodes.nonneg hl' hu' _ _) (Nat.cast_nonneg _)

end
end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Ticket.sound
