import Even.Result
import Accord.Main
import Price.Check

/- The signed objective, guards and links are compared as a single
   charge. Gram blocks are averaged at their own Bernstein nodes.
   Only the remaining prices are used individually. -/
namespace L128.Bound23.Lanes
open Erdos128 Host Universal Price Cover
set_option maxHeartbeats 1400000
universe u

theorem split_bill (f : Term → ℝ) (xs : List Term)
    (h : ∀ x ∈ xs, 4 ≤ x.group → 0 ≤ f x) :
    ((xs.filter (fun x => decide (x.group < 3))).map f).sum +
      ((xs.filter (fun x => x.group == 3)).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases h₁ : x.group < 3
    · have h₂ : x.group ≠ 3 := by omega
      simp only [List.filter_cons,h₁,decide_true,beq_eq_false_iff_ne.mpr h₂,
        Bool.false_eq_true,if_false,if_true,List.map_cons,List.sum_cons]
      linarith only [ht]
    by_cases h₂ : x.group = 3
    · simp only [List.filter_cons,h₁,decide_false,h₂,beq_self_eq_true,
        Bool.false_eq_true,if_false,if_true,List.map_cons,List.sum_cons]
      norm_num
      linarith only [ht]
    have hx := h x List.mem_cons_self (by omega)
    simp only [List.filter_cons,h₁,decide_false,beq_eq_false_iff_ne.mpr h₂,
      Bool.false_eq_true,if_false,List.map_cons,List.sum_cons]
    linarith only [ht,hx]

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
theorem contradiction {p : Program} (hp : p ∈ programs) (tf : TriangleFree G)
    (hw : Normalized w) (ha : Holds p.slab.active (density G w))
    (h : ∀ x ∈ p.rows, 4 ≤ x.group → 0 ≤ valueAt p.slab tf w x) : False := by
  have hc := support_charge tf hw hp ha
  have hg := gram_prices tf hw hp ha
  have hs := split_bill _ _ h
  exact (not_lt.mpr ((le_add_of_le_of_nonneg hc hg).trans hs)) (signed_sum hp tf hw ha)

theorem complete (tf : TriangleFree G) (hw : Normalized w)
    (h : ∀ p ∈ programs, Paid.{u} p.slab (p.rows.filter (fun x=>decide (4≤x.group)))) :
    HasCheapHalf G w (23/1000) := by
  by_contra hn
  have ce := (noCheapHalf_iff_not_hasCheapHalf G w _).mpr hn
  obtain ⟨p,hp,ha,hs,_⟩ := one_failed_sum tf hw ce
  exact contradiction hp tf hw ha fun x hx hg =>
    h p hp tf hw ce hs x (List.mem_filter.mpr ⟨hx,decide_eq_true hg⟩)

end L128.Bound23.Lanes
#print axioms L128.Bound23.Lanes.contradiction
#print axioms L128.Bound23.Lanes.complete
