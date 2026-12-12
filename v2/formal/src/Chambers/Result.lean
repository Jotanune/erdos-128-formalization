import Bound23.SumAll
import Chambers.ResultB
import Chambers.ResultC

/-! All direct quota rows. The low interval uses no partition theorem.
The central interval uses the stated unweighted partition hypothesis. -/
namespace L128.Bound23.Price.Chambers
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

theorem doneEmpty {s : Slab} {xs : List Lanes.Term} (h : xs = []) : Paid.{u} s xs := by
  rw [h]
  intro V _ G w tf hw ce hr x hx
  contradiction

theorem prices (bcl : Selection.Partitions.{u}) {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact doneEmpty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact portfolioB
  · exact portfolioC bcl
  · exact doneEmpty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact doneEmpty (List.length_eq_zero_iff.mp (by decide +kernel))
  · exact doneEmpty (List.length_eq_zero_iff.mp (by decide +kernel))

theorem lengths : programs.map (fun p => (p.rows.filter (belongs p.slab)).length) =
    [0,154,6,0,0,0] := by decide +kernel

end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.prices
#print axioms L128.Bound23.Price.Chambers.lengths
