import Bound23.Digested
import Bound23.Patterns

/- Exact linkage of the direct schedule, the physical fields and the
   actual dual multipliers. Each of the two prices charged for a
   shared rule uses exactly the same choices at the original anchors. -/
namespace L128.Bound23
open Erdos128 Host Universal Bank Flags
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option Elab.async false

def Rule.count (q : Rule) : ℕ := if q.second = 0 then 1 else 2
def Rule.nodes (q : Rule) : ℕ := if q.inner.isSome then 3 else 2

theorem linkage : direct.all (linked table) = true := by decide +kernel
theorem count_fees : (direct.map Rule.count).sum = 6404 := by decide +kernel
theorem count_nodes : (direct.map Rule.nodes).sum = 9132 := by decide +kernel

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {q : Rule} {t : ℝ}

theorem direct_charge (hq : q ∈ direct)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ (table q.f).rooted G w q t :=
  rooted_charge (table_ok q.f) (direct_ok hq) tf hw ce ht hu he

theorem charged_twice (hq : q ∈ direct)
    (tf : TriangleFree G) (hw : Normalized w) (ce : NoCheapHalf G w (23/1000))
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (he : density G w = linear t (q.lo/10000) (q.hi/10000)) :
    0 ≤ q.fee * (table q.f).rooted G w q t ∧
    0 ≤ q.second * (table q.f).rooted G w q t := by
  have H := direct_charge hq tf hw ce ht hu he
  exact ⟨mul_nonneg (Nat.cast_nonneg _) H,mul_nonneg (Nat.cast_nonneg _) H⟩

end
end L128.Bound23
#print axioms L128.Bound23.linkage
#print axioms L128.Bound23.count_fees
#print axioms L128.Bound23.count_nodes
#print axioms L128.Bound23.direct_charge
#print axioms L128.Bound23.charged_twice
