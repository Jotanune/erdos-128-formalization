import Fork.Chains
import Fork.Joints

/- Scope of the two branches. The test on the ledger below is a
condition on the index in a particular program. Paid proves each
selected, signed term nonnegative at the original graph and weights. -/
namespace L128.Bound23.Price.Fork
open Lanes
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

private theorem zero {s : Slab} {xs : List Lanes.Term} (h : xs.length=0) :
    Paid.{u} s xs := by
  intro _ _ _ _ _ _ _ _ _ hx
  rw [List.length_eq_zero_iff.mp h] at hx
  contradiction

theorem prices (bcl : Selection.Partitions.{u}) {p : Program} (hp : p ∈ programs) :
    Paid.{u} p.slab (p.rows.filter (belongs p.slab)) := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact completed (concat (by decide) (by decide)
      (Chains.complete bcl) (Joints.completeA bcl)) (by decide +kernel)
  · exact zero (by decide +kernel)
  · exact completed (Joints.completeC bcl) (by decide +kernel)
  · exact completed (Joints.completeD bcl) (by decide +kernel)
  · exact completed (Joints.completeE bcl) (by decide +kernel)
  · exact zero (by decide +kernel)

end L128.Bound23.Price.Fork
#print axioms L128.Bound23.Price.Fork.prices
#print axioms L128.Bound23.Price.Fork.lengths

