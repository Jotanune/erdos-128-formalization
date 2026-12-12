import Projection.Deposit.Issue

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

/-- Materialize each matrix exactly once. These definitions are extensionally
the same as the direct expression. The boundaries prevent repeated expansion
of a dense table for each of the ordered mask quadruples. -/
@[noinline] def cacheGrid (n : ℕ) (xs : List Fork.Outer) :=
  Fork.build n n (Fork.material xs)
@[noinline] def cacheOutput (s : Fork.Stamp) (Q : Fork.Table) :=
  Fork.output Atlas.page s (Fork.atM Q)
def express (p : Policy) (q : Flat) :=
  let s:=p.chart
  let send b:=cacheOutput s.stamp (cacheGrid s.stamp.n (q.baskets.map (Basket.row s b)))
  Offer.mk s.west (send false) (send true)
def cleared (p : Policy) (q : Flat) (o : Offer) :=
  q.check p && decide (o=express p q)
theorem clears {p : Policy} {q : Flat} {o : Offer} (h : cleared p q o=true) :
    honored p q o=true := h

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.clears
