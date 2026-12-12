import Fork.Lift
import Fork.Batch

/- The signed columns, multiplicities and node charges are all checked
against the same slab and term values used by the final ceiling. -/
namespace L128.Bound23.Price.Fork
open Erdos128 Host Universal Universal.Terminal Curve.Reserve
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Chain where
  stamp : Stamp
  action : Buy
  proof : Two
  fees : List Ticket

def Chain.offer (a : Sheet) (x : Chain) : Quote :=
  ⟨x.stamp.test && x.action.test && x.proof.test,
   output a x.stamp (atM (x.action.project x.stamp x.proof)),x.fees⟩

universe u

theorem Chain.promise {a : Sheet} {s : Slab} (bcl : Selection.Partitions.{u})
    (ha : Proof 0 410 a) (hh : s.support.hi ≤ 59/200) (x : Chain) :
    Promise.{u} s (offer a x) := by
  intro V _ G w tf hw ce hr h
  simp only [offer,Bool.and_eq_true] at h
  have hh' : (s.support.hi:ℝ) ≤ ((59/200:ℚ):ℝ) := by exact_mod_cast hh
  norm_num at hh'
  have hi : density G w ≤ 59/200 := hr.2.trans hh'
  have sc : Scope G w := ⟨tf,hw,ce,hi.trans (by norm_num)⟩
  unfold offer
  refine project (Q:=atM (x.action.project x.stamp x.proof)) ha h.1.1 tf hw ?_
  exact fun _ hh => Buy.realise bcl sc hi h.1.1 hh h.1.2 h.2

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.Chain.promise
