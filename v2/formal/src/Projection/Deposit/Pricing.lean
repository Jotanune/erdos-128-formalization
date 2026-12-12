import Projection.Deposit.Issue
import Projection.Coupon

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

open Universal Cover Lanes
structure Tag where
  slot : ℕ
  via : Coupon

def priceTest (O : List Offer) (m : ℕ→Tag) (s : Slab) (x : Lanes.Term) :=
  match O[(m x.ident).slot]? with
  | none=>false
  | some k=>
    decide ((k.lo:ℚ)≤10000*s.support.lo ∧ 10000*s.support.hi≤(k.hi:ℚ)) &&
    (m x.ident).via.tests (fun _=>k.line) s x

def Certified (O : List Offer) : Prop := ∀ o∈O,Good.{u} o
theorem Certified.empty : Certified.{u} [] := by intro o ho;contradiction
theorem Certified.next {O : List Offer} {o : Offer} (ho : Good.{u} o) (h : Certified.{u} O) :
    Certified.{u} (o::O) := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl|hs
  · exact ho
  · exact h k hs

theorem paid {O : List Offer} {m : ℕ→Tag} (h : checks .reserve (priceTest O m)=true)
    (hu : Certified.{u} O) {p : Program} (hp : p∈programs) :
    Paid.{u} p.slab (p.rows.filter (tagged .reserve p.slab)) := by
  intro V _ G w tf hw ce hr x hx
  have he:=extracted h hp hx
  unfold priceTest at he
  cases hk : O[(m x.ident).slot]? with
  | none=>rw [hk] at he; contradiction
  | some k=>
    rw [hk] at he
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    have hl : (k.lo:ℝ)≤10000*(p.slab.support.lo:ℝ) := by exact_mod_cast he.1.1
    have hh : 10000*(p.slab.support.hi:ℝ)≤(k.hi:ℝ) := by exact_mod_cast he.1.2
    have hu':=hu k (List.mem_of_getElem? hk) tf hw ce
      (hl.trans (mul_le_mul_of_nonneg_left hr.1 (by norm_num)))
      ((mul_le_mul_of_nonneg_left hr.2 (by norm_num)).trans hh)
    exact Coupon.paid tf hw hr (fun _=>hu') he.2

end Deposit
end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Deposit.Certified.empty
#print axioms L128.Bound23.Price.Projection.Deposit.Certified.next
#print axioms L128.Bound23.Price.Projection.Deposit.paid
