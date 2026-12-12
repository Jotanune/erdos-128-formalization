import Projection.Deposit.Approve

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
namespace Rooted
variable {s : Chart} [Fintype V] {r : ℕ→V} (h : Rooted s G w r)
include h

theorem ready (b : Bool) (hu : 0≤u0 s G w r b) :
    AllValid (field s G w r) (plain (s.axis b)) := by
  have H:=h.attached b hu
  intro t ht
  simp only [plain,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact simple_valid (by rw [value_one];norm_num)
  · exact H.priceD (by norm_num)
  · exact H.priceI (by norm_num)
  · exact H.ratioD (by norm_num)
  · exact H.ratioI (by norm_num)

theorem by_corner (hs : s.sc=false) (b : Bool) (hu : 0≤u0 s G w r b)
    (j : ℕ) (hj : j<4) :
    Valid (field s G w r) ((s.axis b).free (s.balance-scale 2 (s.corner b j))) := by
  have Z:=root_mark h.live.sc.tf (h.split b) (r j)
  apply (h.attached b hu).free (Z:=restricted (load s G w r (side b)) (neighborSites G (r j)))
    (U:=fun i=>load s G w r (side b) i-restricted (load s G w r (side b)) (neighborSites G (r j)) i)
  rw [value_sub,h.balanced,value_scale,h.free_mass hs b j hj]
  push_cast
  exact Z

theorem guarded (hs : s.sc=false) (b : Bool) (hu : 0≤u0 s G w r b) (K : Array ℕ) :
    Valid (field s G w r) (checkpoint s b K) := by
  apply simple_valid
  rw [value_mul,h.bias,h.average hs]
  apply mul_nonneg hu
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (h.live.sc.hw.1 i) (by push_cast;positivity)

theorem sound (b : Bool) (hu : 0≤u0 s G w r b) (g : Guards) :
    AllValid (field s G w r) (clauses s b g) := by
  cases hs:s.sc <;> simp only [clauses,hs,Bool.false_eq_true,↓reduceIte]
  · exact ((h.ready b hu).append (AllValid.map fun j hj=>
      h.by_corner hs b hu j (List.mem_range.mp hj))).append
      (AllValid.map fun K _=>h.guarded hs b hu K)
  · exact ((h.primary b hu).append (h.signs hs)).append (h.reserve hs b hu)

end Rooted

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.ready
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.by_corner
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.guarded
#print axioms L128.Bound23.Price.Projection.Deposit.Rooted.sound
